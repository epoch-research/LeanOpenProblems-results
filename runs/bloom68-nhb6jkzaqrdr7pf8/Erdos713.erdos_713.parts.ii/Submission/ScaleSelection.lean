import FormalConjecturesUtil
import Submission.Basic
import Submission.Peeling

/-!
# Extremal GraphPerturbations and Scale Selection for Erdős Problem 713
-/

open Filter SimpleGraph Asymptotics Topology Finset

set_option linter.unusedSectionVars false

namespace Erdos713

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacency predicate for `extGraph H S`. -/
def extGraphAdj {m : ℕ} (H : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (a b : Fin (m + 1)) : Prop :=
  (∃ i j : Fin m, a = i.castSucc ∧ b = j.castSucc ∧ H.Adj i j) ∨
  (∃ i ∈ S, a = i.castSucc ∧ b = Fin.last m) ∨
  (∃ i ∈ S, a = Fin.last m ∧ b = i.castSucc)

/-- Given `H : SimpleGraph (Fin m)` and `S : Finset (Fin m)`, `extGraph H S` is the graph on
`Fin (m + 1)` obtained by adding `Fin.last m` adjacent to the vertices of `S` (via `Fin.castSucc`). -/
def extGraph {m : ℕ} (H : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    SimpleGraph (Fin (m + 1)) where
  Adj := extGraphAdj H S
  symm := ⟨fun a b h => by
    rcases h with ⟨i, j, rfl, rfl, hij⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact Or.inl ⟨j, i, rfl, rfl, hij.symm⟩
    · exact Or.inr (Or.inr ⟨i, hi, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨i, j, ha, hb, hij⟩ | ⟨i, _, ha, hb⟩ | ⟨i, _, ha, hb⟩
    · have hij_eq : i = j := Fin.castSucc_injective m (ha.symm.trans hb)
      exact H.loopless.irrefl i (hij_eq ▸ hij)
    · exact Fin.castSucc_ne_last i (ha.symm.trans hb)
    · exact Fin.castSucc_ne_last i (hb.symm.trans ha)⟩

lemma extGraph_adj_castSucc {m : ℕ} (H : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (i j : Fin m) :
    (extGraph H S).Adj i.castSucc j.castSucc ↔ H.Adj i j := by
  constructor
  · intro h
    rcases h with ⟨i', j', hi, hj, hij⟩ | ⟨i', _, _, hj⟩ | ⟨i', _, hi, _⟩
    · have hi' : i = i' := Fin.castSucc_injective m hi
      have hj' : j = j' := Fin.castSucc_injective m hj
      rwa [hi', hj']
    · exact absurd hj (Fin.castSucc_ne_last j)
    · exact absurd hi (Fin.castSucc_ne_last i)
  · intro h
    exact Or.inl ⟨i, j, rfl, rfl, h⟩

lemma extGraph_adj_last_right {m : ℕ} (H : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (i : Fin m) :
    (extGraph H S).Adj i.castSucc (Fin.last m) ↔ i ∈ S := by
  constructor
  · intro h
    rcases h with ⟨i', j', _, hj, _⟩ | ⟨i', hi', hi, _⟩ | ⟨i', _, hi, _⟩
    · exact absurd hj.symm (Fin.castSucc_ne_last j')
    · have hi_eq : i = i' := Fin.castSucc_injective m hi
      rwa [hi_eq]
    · exact absurd hi (Fin.castSucc_ne_last i)
  · intro hi
    exact Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)

lemma card_edgeFinset_extGraph_ge {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (S : Finset (Fin m)) [DecidableRel (extGraph H S).Adj] :
    #H.edgeFinset + #S ≤ #(extGraph H S).edgeFinset := by
  have h_deg : #S ≤ (extGraph H S).degree (Fin.last m) := by
    rw [← card_neighborFinset_eq_degree, ← card_map Fin.castSuccEmb]
    apply card_le_card
    intro x hx
    rcases mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [(extGraph H S).mem_neighborFinset]
    exact ((extGraph_adj_last_right H S i).mpr hi).symm
  let f : Sym2 (Fin m) ↪ Sym2 (Fin (m + 1)) :=
    ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective m)⟩
  have h_del : #H.edgeFinset ≤ #((extGraph H S).deleteIncidenceSet (Fin.last m)).edgeFinset := by
    rw [← card_map f]
    apply card_le_card
    intro e he
    rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ i j =>
      simp only [f, Function.Embedding.coeFn_mk, Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he₀ ⊢
      rw [deleteIncidenceSet_adj]
      exact ⟨(extGraph_adj_castSucc H S i j).mpr he₀,
        Fin.castSucc_ne_last i, Fin.castSucc_ne_last j⟩
  have h_eq := card_edgeFinset_deleteIncidenceSet (extGraph H S) (Fin.last m)
  have h_le := degree_le_card_edgeFinset (extGraph H S) (Fin.last m)
  omega

/-- Adding a vertex adjacent to `S : Finset (Fin m)` when `extremalNumber (m + 1) G < #H.edgeFinset + #S`
produces a partial copy of `G - u₀` in `H` mapping `G.neighborFinset u₀` into `S`. -/
lemma exists_copy_deleteIncidenceSet_of_lt_add_card
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    {S : Finset (Fin m)}
    (hH_free : G.Free H) (hS : extremalNumber (m + 1) G < #H.edgeFinset + #S) :
    ∃ u₀ : V, ∃ ψ : V → Fin m,
      (∀ a b : V, a ≠ u₀ → b ≠ u₀ → ψ a = ψ b → a = b) ∧
      (∀ a b : V, a ≠ u₀ → b ≠ u₀ → G.Adj a b → H.Adj (ψ a) (ψ b)) ∧
      (∀ w ∈ G.neighborFinset u₀, ψ w ∈ S) := by
  classical
  have h_lt : extremalNumber (Fintype.card (Fin (m + 1))) G < #(extGraph H S).edgeFinset := by
    rw [Fintype.card_fin]
    exact lt_of_lt_of_le hS (card_edgeFinset_extGraph_ge H S)
  obtain ⟨φ⟩ := IsContained.of_extremalNumber_lt_card_edgeFinset h_lt
  have h_uses_last : ∃ u₀ : V, φ u₀ = Fin.last m := by
    by_contra h_none
    have h_none' : ∀ u₀ : V, φ u₀ ≠ Fin.last m := fun u₀ h => h_none ⟨u₀, h⟩
    let ψ₀ : V → Fin m := fun v => (φ v).castPred (h_none' v)
    have hψ₀_cast : ∀ v : V, (ψ₀ v).castSucc = φ v := fun v => Fin.castSucc_castPred (φ v) (h_none' v)
    have hψ₀_inj : Function.Injective ψ₀ := by
      intro a b hab
      exact φ.injective ((hψ₀_cast a).symm.trans ((congrArg Fin.castSucc hab).trans (hψ₀_cast b)))
    have hψ₀_hom : ∀ {a b : V}, G.Adj a b → H.Adj (ψ₀ a) (ψ₀ b) := by
      intro a b hab
      rw [← extGraph_adj_castSucc H S, hψ₀_cast a, hψ₀_cast b]
      exact φ.toHom.map_rel' hab
    exact hH_free ⟨{ toHom := { toFun := ψ₀, map_rel' := hψ₀_hom }, injective' := hψ₀_inj }⟩
  rcases h_uses_last with ⟨u₀, hu₀⟩
  have h_ne_last : ∀ v : V, v ≠ u₀ → φ v ≠ Fin.last m := by
    intro v hv h_eq
    exact hv (φ.injective (h_eq.trans hu₀.symm))
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hH_empty : H.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ i _ => exact Fin.elim0 i
    have hS_empty : S = ∅ := by
      ext i
      exact Fin.elim0 i
    simp only [hH_empty, hS_empty, card_empty, add_zero] at hS
    omega
  let default_v : Fin m := ⟨0, hm_pos⟩
  let ψ : V → Fin m := fun v =>
    if hv : v = u₀ then default_v else (φ v).castPred (h_ne_last v hv)
  have hψ_cast : ∀ v : V, v ≠ u₀ → (ψ v).castSucc = φ v := by
    intro v hv
    simp only [ψ, dif_neg hv, Fin.castSucc_castPred]
  refine ⟨u₀, ψ, ?_, ?_, ?_⟩
  · intro a b ha hb hab
    exact φ.injective ((hψ_cast a ha).symm.trans ((congrArg Fin.castSucc hab).trans (hψ_cast b hb)))
  · intro a b ha hb hab
    rw [← extGraph_adj_castSucc H S, hψ_cast a ha, hψ_cast b hb]
    exact φ.toHom.map_rel' hab
  · intro w hw
    have hadj : G.Adj u₀ w := (G.mem_neighborFinset u₀ w).mp hw
    have hne : w ≠ u₀ := (G.ne_of_adj hadj).symm
    have h_ext_adj : (extGraph H S).Adj (ψ w).castSucc (Fin.last m) := by
      rw [hψ_cast w hne, ← hu₀]
      exact (φ.toHom.map_rel' hadj).symm
    exact (extGraph_adj_last_right H S (ψ w)).mp h_ext_adj

/-- Upgraded 1-vertex extension lemma when `Fintype.card V ≤ m`: produces `u₀ : V` with
`G.degree u₀ ≠ 0` and a globally injective `Copy (G.deleteIncidenceSet u₀) H` mapping
`G.neighborFinset u₀` into `S`. -/
lemma exists_copy_deleteIncidenceSet_of_lt_add_card_of_card_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    {S : Finset (Fin m)}
    (hH_free : G.Free H) (hS : extremalNumber (m + 1) G < #H.edgeFinset + #S) :
    ∃ u₀ : V, G.degree u₀ ≠ 0 ∧
      ∃ ψ : (G.deleteIncidenceSet u₀).Copy H,
        ∀ w ∈ G.neighborFinset u₀, ψ w ∈ S := by
  rcases exists_copy_deleteIncidenceSet_of_lt_add_card hH_free hS with
    ⟨u₀, ψ₀, hψ₀_inj, hψ₀_adj, hψ₀_S⟩
  have h_card_lt : #((univ.erase u₀).image ψ₀) < #(univ : Finset (Fin m)) := by
    have h1 : #((univ.erase u₀).image ψ₀) ≤ #(univ.erase u₀) := card_image_le
    have h2 : #(univ.erase u₀) < Fintype.card V := card_erase_lt_of_mem (mem_univ u₀)
    rw [card_univ, Fintype.card_fin]
    omega
  rcases exists_mem_notMem_of_card_lt h_card_lt with ⟨z₀, _, hz₀⟩
  let ψ_fun : V → Fin m := fun v => if v = u₀ then z₀ else ψ₀ v
  have hψ_ne : ∀ v : V, v ≠ u₀ → ψ_fun v = ψ₀ v := fun v hv => if_neg hv
  have hψ_inj : Function.Injective ψ_fun := by
    intro a b hab
    by_cases ha : a = u₀ <;> by_cases hb : b = u₀
    · rw [ha, hb]
    · exfalso
      have h1 : ψ_fun a = z₀ := if_pos ha
      have h2 : ψ_fun b = ψ₀ b := if_neg hb
      have h_mem : z₀ ∈ (univ.erase u₀).image ψ₀ :=
        mem_image.mpr ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩, h2.symm.trans (hab.symm.trans h1)⟩
      exact hz₀ h_mem
    · exfalso
      have h1 : ψ_fun a = ψ₀ a := if_neg ha
      have h2 : ψ_fun b = z₀ := if_pos hb
      have h_mem : z₀ ∈ (univ.erase u₀).image ψ₀ :=
        mem_image.mpr ⟨a, mem_erase.mpr ⟨ha, mem_univ a⟩, h1.symm.trans (hab.trans h2)⟩
      exact hz₀ h_mem
    · rw [hψ_ne a ha, hψ_ne b hb] at hab
      exact hψ₀_inj a b ha hb hab
  have hψ_hom : ∀ {a b : V}, (G.deleteIncidenceSet u₀).Adj a b → H.Adj (ψ_fun a) (ψ_fun b) := by
    intro a b hab
    rcases deleteIncidenceSet_adj.mp hab with ⟨hadj, ha, hb⟩
    rw [hψ_ne a ha, hψ_ne b hb]
    exact hψ₀_adj a b ha hb hadj
  let ψ : (G.deleteIncidenceSet u₀).Copy H :=
    { toHom := { toFun := ψ_fun, map_rel' := hψ_hom }, injective' := hψ_inj }
  have h_deg_ne : G.degree u₀ ≠ 0 := by
    intro h_deg0
    have h_full_hom : ∀ {a b : V}, G.Adj a b → H.Adj (ψ_fun a) (ψ_fun b) := by
      intro a b hab
      have ha : a ≠ u₀ := by
        intro rfl
        have : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
        have : G.degree a ≠ 0 := by
          rw [← card_neighborFinset_eq_degree]
          exact ne_of_gt (card_pos.mpr ⟨b, this⟩)
        exact this h_deg0
      have hb : b ≠ u₀ := by
        intro rfl
        have : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
        have : G.degree b ≠ 0 := by
          rw [← card_neighborFinset_eq_degree]
          exact ne_of_gt (card_pos.mpr ⟨a, this⟩)
        exact this h_deg0
      exact hψ_hom (deleteIncidenceSet_adj.mpr ⟨hab, ha, hb⟩)
    exact hH_free ⟨{ toHom := { toFun := ψ_fun, map_rel' := h_full_hom }, injective' := hψ_inj }⟩
  refine ⟨u₀, h_deg_ne, ψ, ?_⟩
  intro w hw
  have hadj : G.Adj u₀ w := (G.mem_neighborFinset u₀ w).mp hw
  have hne : w ≠ u₀ := (G.ne_of_adj hadj).symm
  change ψ_fun w ∈ S
  rw [hψ_ne w hne]
  exact hψ₀_S w hw

/-- In any `G`-free graph `H` on `Fin m`, every vertex `v` has degree at least
`#H.edgeFinset - extremalNumber (m - 1) G`. -/
lemma sub_extremalNumber_le_degree {G : SimpleGraph V} {m : ℕ}
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H) (v : Fin m) :
    #H.edgeFinset - extremalNumber (m - 1) G ≤ H.degree v := by
  have h_del := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hH_free v
  rw [Fintype.card_fin] at h_del
  have h_eq := card_edgeFinset_deleteIncidenceSet H v
  have h_le := degree_le_card_edgeFinset H v
  omega

/-- Adjacency predicate for `rewireGraph H x₀ S`, obtained from `H.deleteIncidenceSet x₀`
by connecting `x₀` to `S \ {x₀}`. -/
def rewireGraphAdj {m : ℕ} (H : SimpleGraph (Fin m)) (x₀ : Fin m) (S : Finset (Fin m))
    (a b : Fin m) : Prop :=
  (H.deleteIncidenceSet x₀).Adj a b ∨
  (a = x₀ ∧ b ∈ S ∧ b ≠ x₀) ∨
  (b = x₀ ∧ a ∈ S ∧ a ≠ x₀)

/-- Rewiring the neighborhood of `x₀` in `H` to `S \ {x₀}` on the same vertex type `Fin m`. -/
def rewireGraph {m : ℕ} (H : SimpleGraph (Fin m)) (x₀ : Fin m) (S : Finset (Fin m)) :
    SimpleGraph (Fin m) where
  Adj := rewireGraphAdj H x₀ S
  symm := ⟨fun a b h => by
    rcases h with h | ⟨rfl, hb, hne⟩ | ⟨rfl, ha, hne⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, hb, hne⟩)
    · exact Or.inr (Or.inl ⟨rfl, ha, hne⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩
    · exact (H.deleteIncidenceSet x₀).loopless.irrefl a h
    · exact hne rfl
    · exact hne rfl⟩

lemma rewireGraph_adj_of_ne {m : ℕ} (H : SimpleGraph (Fin m)) (x₀ : Fin m) (S : Finset (Fin m))
    {a b : Fin m} (ha : a ≠ x₀) (hb : b ≠ x₀) :
    (rewireGraph H x₀ S).Adj a b ↔ (H.deleteIncidenceSet x₀).Adj a b := by
  constructor
  · intro h
    rcases h with h | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact h
    · exact absurd rfl ha
    · exact absurd rfl hb
  · intro h
    exact Or.inl h

lemma rewireGraph_adj_left {m : ℕ} (H : SimpleGraph (Fin m)) (x₀ : Fin m) (S : Finset (Fin m))
    {b : Fin m} (hb : b ≠ x₀) :
    (rewireGraph H x₀ S).Adj x₀ b ↔ b ∈ S := by
  constructor
  · intro h
    rcases h with h | ⟨_, hbS, _⟩ | ⟨rfl, _, hne⟩
    · rw [deleteIncidenceSet_adj] at h
      exact absurd rfl h.2.1
    · exact hbS
    · exact absurd rfl hb
  · intro hbS
    exact Or.inr (Or.inl ⟨rfl, hbS, hb⟩)

lemma card_edgeFinset_rewireGraph_ge {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (x₀ : Fin m) (S : Finset (Fin m)) (hx₀ : x₀ ∉ S)
    [DecidableRel (rewireGraph H x₀ S).Adj] :
    #H.edgeFinset + #S ≤ #(rewireGraph H x₀ S).edgeFinset + H.degree x₀ := by
  have h_deg : #S ≤ (rewireGraph H x₀ S).degree x₀ := by
    rw [← card_neighborFinset_eq_degree]
    apply card_le_card
    intro b hb
    have hne : b ≠ x₀ := fun h => hx₀ (h ▸ hb)
    rw [(rewireGraph H x₀ S).mem_neighborFinset]
    exact (rewireGraph_adj_left H x₀ S hne).mpr hb
  have h_del : #(H.deleteIncidenceSet x₀).edgeFinset ≤
      #((rewireGraph H x₀ S).deleteIncidenceSet x₀).edgeFinset := by
    apply card_le_card
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet] at he ⊢
      rw [deleteIncidenceSet_adj] at he ⊢
      exact ⟨Or.inl (by rw [deleteIncidenceSet_adj]; exact he), he.2.1, he.2.2⟩
  have h_eq1 := card_edgeFinset_deleteIncidenceSet H x₀
  have h_le1 := degree_le_card_edgeFinset H x₀
  have h_eq2 := card_edgeFinset_deleteIncidenceSet (rewireGraph H x₀ S) x₀
  have h_le2 := degree_le_card_edgeFinset (rewireGraph H x₀ S) x₀
  omega

/-- Rewiring `x₀` to `S` when `x₀ ∉ S` and `extremalNumber m G + H.degree x₀ < #H.edgeFinset + #S`
(in particular, when `#H.edgeFinset = extremalNumber m G` and `H.degree x₀ < #S`) produces an
injective map `φ : V → Fin m` with `φ u₀ = x₀` embedding `G - u₀` into `H.deleteIncidenceSet x₀`
and sending `G.neighborFinset u₀` into `S`. -/
lemma exists_copy_deleteIncidenceSet_of_rewire
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    {x₀ : Fin m} {S : Finset (Fin m)} (hx₀ : x₀ ∉ S)
    (hH_free : G.Free H)
    (hS : extremalNumber m G + H.degree x₀ < #H.edgeFinset + #S) :
    ∃ u₀ : V, ∃ φ : V → Fin m,
      Function.Injective φ ∧
      φ u₀ = x₀ ∧
      (∀ a b : V, a ≠ u₀ → b ≠ u₀ → G.Adj a b → (H.deleteIncidenceSet x₀).Adj (φ a) (φ b)) ∧
      (∀ w ∈ G.neighborFinset u₀, φ w ∈ S) := by
  classical
  have h_edge := card_edgeFinset_rewireGraph_ge H x₀ S hx₀
  have h_lt : extremalNumber (Fintype.card (Fin m)) G < #(rewireGraph H x₀ S).edgeFinset := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨φ⟩ := IsContained.of_extremalNumber_lt_card_edgeFinset h_lt
  have h_uses_x₀ : ∃ u₀ : V, φ u₀ = x₀ := by
    by_contra h_none
    have h_none' : ∀ u₀ : V, φ u₀ ≠ x₀ := fun u₀ h => h_none ⟨u₀, h⟩
    have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
      intro a b hab
      have h_adj := φ.toHom.map_rel' hab
      have h_del := (rewireGraph_adj_of_ne H x₀ S (h_none' a) (h_none' b)).mp h_adj
      exact (deleteIncidenceSet_adj.mp h_del).1
    exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := φ.injective }⟩
  rcases h_uses_x₀ with ⟨u₀, hu₀⟩
  have h_ne : ∀ v : V, v ≠ u₀ → φ v ≠ x₀ := by
    intro v hv h_eq
    exact hv (φ.injective (h_eq.trans hu₀.symm))
  refine ⟨u₀, φ, φ.injective, hu₀, ?_, ?_⟩
  · intro a b ha hb hab
    exact (rewireGraph_adj_of_ne H x₀ S (h_ne a ha) (h_ne b hb)).mp (φ.toHom.map_rel' hab)
  · intro w hw
    have hadj : G.Adj u₀ w := (G.mem_neighborFinset u₀ w).mp hw
    have hne : w ≠ u₀ := (G.ne_of_adj hadj).symm
    have h_rew_adj : (rewireGraph H x₀ S).Adj x₀ (φ w) := by
      have h1 : (rewireGraph H x₀ S).Adj (φ u₀) (φ w) := φ.toHom.map_rel' hadj
      rwa [hu₀] at h1
    exact (rewireGraph_adj_left H x₀ S (h_ne w hne)).mp h_rew_adj

/-- Greedy Disjoint Hyperedge Packing Lemma: if `𝒢` is a family of nonempty subsets of capacity `≤ q`
and every subset `S ⊆ U` of cardinality `≥ K` contains a member of `𝒢`, then for every `t : ℕ`
with `K + t * q ≤ #U`, `𝒢` contains a pairwise-disjoint subfamily `ℱ ⊆ 𝒢` of subsets of `U`
with `#ℱ = t + 1`. -/
lemma exists_disjoint_subfamily_of_hitting {α : Type*} [DecidableEq α]
    {𝒢 : Finset (Finset α)} {U : Finset α} {K q : ℕ}
    (h_nonempty : ∀ E ∈ 𝒢, E.Nonempty)
    (hq : ∀ E ∈ 𝒢, #E ≤ q)
    (h_hit : ∀ S ⊆ U, K ≤ #S → ∃ E ∈ 𝒢, E ⊆ S) :
    ∀ t : ℕ, K + t * q ≤ #U →
      ∃ ℱ ⊆ 𝒢, #ℱ = t + 1 ∧ (∀ E ∈ ℱ, E ⊆ U) ∧
        (ℱ : Set (Finset α)).PairwiseDisjoint id := by
  intro t
  induction t generalizing U with
  | zero =>
    intro hU
    rw [Nat.zero_mul, add_zero] at hU
    rcases h_hit U (Subset.refl U) hU with ⟨E, hE_mem, hE_sub⟩
    refine ⟨{E}, singleton_subset_iff.mpr hE_mem, card_singleton E, ?_, ?_⟩
    · intro A hA
      rw [mem_singleton.mp hA]
      exact hE_sub
    · simp [Set.PairwiseDisjoint]
  | succ t ih =>
    intro hU
    have hU_K : K ≤ #U := by omega
    rcases h_hit U (Subset.refl U) hU_K with ⟨E₀, hE₀_mem, hE₀_sub⟩
    let U' := U \ E₀
    have h_hit' : ∀ S ⊆ U', K ≤ #S → ∃ E ∈ 𝒢, E ⊆ S := by
      intro S hS hSK
      exact h_hit S (Subset.trans hS sdiff_subset) hSK
    have hE₀_card : #E₀ ≤ q := hq E₀ hE₀_mem
    have hU'_card : K + t * q ≤ #U' := by
      have h_sdiff : #U - #E₀ ≤ #U' := le_card_sdiff E₀ U
      have h_mul : K + (t + 1) * q = K + t * q + q := by ring
      omega
    rcases ih h_hit' hU'_card with ⟨ℱ', hℱ'_sub, hℱ'_card, hℱ'_U', hℱ'_disj⟩
    have hE₀_disj : ∀ E ∈ ℱ', Disjoint E₀ E := by
      intro E hE
      rw [Finset.disjoint_left]
      intro x hx₀ hxE
      have hxU' : x ∈ U' := hℱ'_U' E hE hxE
      exact (Finset.mem_sdiff.mp hxU').2 hx₀
    have hE₀_notMem : E₀ ∉ ℱ' := by
      intro h_mem
      rcases h_nonempty E₀ hE₀_mem with ⟨x, hx⟩
      exact Finset.disjoint_left.mp (hE₀_disj E₀ h_mem) hx hx
    refine ⟨insert E₀ ℱ', insert_subset_iff.mpr ⟨hE₀_mem, hℱ'_sub⟩, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hE₀_notMem, hℱ'_card]
    · intro E hE
      rcases mem_insert.mp hE with rfl | hE'
      · exact hE₀_sub
      · exact Subset.trans (hℱ'_U' E hE') sdiff_subset
    · rw [coe_insert]
      exact hℱ'_disj.insert fun E hE _ => hE₀_disj E hE

/-- 3-Line Hitting-Set Multiplicity Lemma: if every `E ∈ 𝒢` is nonempty and every subset
`S ⊆ U` of size `≥ K` contains some `E ∈ 𝒢`, then every subset `S ⊆ U` of size `≥ K + t`
contains at least `t + 1` members of `𝒢`. -/
lemma card_filter_subset_ge_of_hitting {α : Type*} [DecidableEq α]
    {𝒢 : Finset (Finset α)} {U : Finset α} {K : ℕ}
    (h_nonempty : ∀ E ∈ 𝒢, E.Nonempty)
    (h_hit : ∀ S ⊆ U, K ≤ #S → ∃ E ∈ 𝒢, E ⊆ S) :
    ∀ t : ℕ, ∀ S ⊆ U, K + t ≤ #S → t + 1 ≤ #{E ∈ 𝒢 | E ⊆ S} := by
  intro t
  induction t with
  | zero =>
    intro S hSU hSK
    rw [add_zero] at hSK
    rcases h_hit S hSU hSK with ⟨E₀, hE₀_mem, hE₀_sub⟩
    exact Nat.succ_le_of_lt (card_pos.mpr ⟨E₀, mem_filter.mpr ⟨hE₀_mem, hE₀_sub⟩⟩)
  | succ t ih =>
    intro S hSU hSK
    have hSK₀ : K ≤ #S := by omega
    rcases h_hit S hSU hSK₀ with ⟨E₀, hE₀_mem, hE₀_sub⟩
    rcases h_nonempty E₀ hE₀_mem with ⟨x₀, hx₀⟩
    have hx₀S : x₀ ∈ S := hE₀_sub hx₀
    let S' := S.erase x₀
    have hS'U : S' ⊆ U := Subset.trans (erase_subset x₀ S) hSU
    have hS'_card : K + t ≤ #S' := by
      have h_er : #S' = #S - 1 := card_erase_of_mem hx₀S
      omega
    have h_ih := ih S' hS'U hS'_card
    have hE₀_notMem : E₀ ∉ {E ∈ 𝒢 | E ⊆ S'} := by
      intro h_mem
      have h_sub : E₀ ⊆ S' := (mem_filter.mp h_mem).2
      exact notMem_erase x₀ S (h_sub hx₀)
    have h_sub_insert : insert E₀ {E ∈ 𝒢 | E ⊆ S'} ⊆ {E ∈ 𝒢 | E ⊆ S} := by
      intro E hE
      rcases mem_insert.mp hE with rfl | hE'
      · exact mem_filter.mpr ⟨hE₀_mem, hE₀_sub⟩
      · rcases mem_filter.mp hE' with ⟨hE_mem, hE_sub'⟩
        exact mem_filter.mpr ⟨hE_mem, Subset.trans hE_sub' (erase_subset x₀ S)⟩
    have h_card := card_le_card h_sub_insert
    rw [card_insert_of_notMem hE₀_notMem] at h_card
    omega

/-- Binomial Shadow Hitting-Set Lemma: if `𝒢` is a family of `j`-element subsets of `U` (`1 ≤ j`)
such that every `K`-element subset of `U` contains at least one member of `𝒢`, then for every
`t : ℕ` with `j ≤ K + t` and `K + t ≤ #U`,
`(t + 1) * (#U).choose j ≤ #𝒢 * (K + t).choose j`. -/
lemma choose_mul_le_card_of_hitting {α : Type*} [DecidableEq α]
    {𝒢 : Finset (Finset α)} {U : Finset α} {K j t : ℕ}
    (hj_pos : 1 ≤ j)
    (h_unif : ∀ E ∈ 𝒢, E ⊆ U ∧ #E = j)
    (h_hit : ∀ S ⊆ U, K ≤ #S → ∃ E ∈ 𝒢, E ⊆ S)
    (hjt : j ≤ K + t) (hKt : K + t ≤ #U) :
    (t + 1) * (#U).choose j ≤ #𝒢 * (K + t).choose j := by
  have h_nonempty : ∀ E ∈ 𝒢, E.Nonempty := by
    intro E hE
    rw [← card_pos, (h_unif E hE).2]
    omega
  let 𝒮 := U.powersetCard (K + t)
  have h_lower : (t + 1) * (#U).choose (K + t) ≤ ∑ S ∈ 𝒮, #{E ∈ 𝒢 | E ⊆ S} := by
    calc (t + 1) * (#U).choose (K + t)
      _ = ∑ _ ∈ 𝒮, (t + 1) := by rw [sum_const, smul_eq_mul, card_powersetCard, mul_comm]
      _ ≤ ∑ S ∈ 𝒮, #{E ∈ 𝒢 | E ⊆ S} := by
        apply sum_le_sum
        intro S hS
        rcases mem_powersetCard.mp hS with ⟨hSU, hS_card⟩
        exact card_filter_subset_ge_of_hitting h_nonempty h_hit t S hSU (by omega)
  have h_swap : (∑ S ∈ 𝒮, #{E ∈ 𝒢 | E ⊆ S}) = ∑ E ∈ 𝒢, #{S ∈ 𝒮 | E ⊆ S} := by
    simp only [card_filter]
    exact sum_comm
  have h_upper_each : ∀ E ∈ 𝒢, #{S ∈ 𝒮 | E ⊆ S} ≤ (#U - j).choose (K + t - j) := by
    intro E hE
    rcases h_unif E hE with ⟨hEU, hE_card⟩
    have h_card_sdiff : #(U \ E) = #U - j := by
      rw [card_sdiff_of_subset hEU, hE_card]
    rw [← h_card_sdiff, ← card_powersetCard]
    apply card_le_card_of_injOn (fun S => S \ E)
    · intro S hS
      rw [mem_coe] at hS ⊢
      rcases mem_filter.mp hS with ⟨hS_mem, hES⟩
      rcases mem_powersetCard.mp hS_mem with ⟨hSU, hS_card⟩
      rw [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hSU (Subset.refl E), ?_⟩
      rw [card_sdiff_of_subset hES, hS_card, hE_card]
    · intro S₁ hS₁ S₂ hS₂ h_eq
      dsimp only at h_eq
      have hES₁ : E ⊆ S₁ := (mem_filter.mp (mem_coe.mp hS₁)).2
      have hES₂ : E ⊆ S₂ := (mem_filter.mp (mem_coe.mp hS₂)).2
      rw [← union_sdiff_of_subset hES₁, ← union_sdiff_of_subset hES₂, h_eq]
  have h_upper : (∑ E ∈ 𝒢, #{S ∈ 𝒮 | E ⊆ S}) ≤ #𝒢 * (#U - j).choose (K + t - j) := by
    calc (∑ E ∈ 𝒢, #{S ∈ 𝒮 | E ⊆ S})
      _ ≤ ∑ _ ∈ 𝒢, (#U - j).choose (K + t - j) := sum_le_sum h_upper_each
      _ = #𝒢 * (#U - j).choose (K + t - j) := by rw [sum_const, smul_eq_mul]
  have h_comb : (t + 1) * (#U).choose (K + t) ≤ #𝒢 * (#U - j).choose (K + t - j) :=
    le_trans h_lower (h_swap ▸ h_upper)
  have h_mul := Nat.mul_le_mul_right ((K + t).choose j) h_comb
  have h_choose_id : (#U).choose (K + t) * (K + t).choose j =
      (#U).choose j * (#U - j).choose (K + t - j) :=
    Nat.choose_mul hjt
  have h_lhs : (t + 1) * (#U).choose (K + t) * (K + t).choose j =
      ((t + 1) * (#U).choose j) * (#U - j).choose (K + t - j) := by
    calc (t + 1) * (#U).choose (K + t) * (K + t).choose j
      _ = (t + 1) * ((#U).choose (K + t) * (K + t).choose j) := by ring
      _ = (t + 1) * ((#U).choose j * (#U - j).choose (K + t - j)) := by rw [h_choose_id]
      _ = ((t + 1) * (#U).choose j) * (#U - j).choose (K + t - j) := by ring
  have h_rhs : #𝒢 * (#U - j).choose (K + t - j) * (K + t).choose j =
      (#𝒢 * (K + t).choose j) * (#U - j).choose (K + t - j) := by ring
  rw [h_lhs, h_rhs] at h_mul
  have h_pos : 0 < (#U - j).choose (K + t - j) := by
    apply Nat.choose_pos
    omega
  exact Nat.le_of_mul_le_mul_right h_mul h_pos

/-- Multi-type Binomial Shadow Hitting-Set Lemma: if `𝒢 : V → Finset (Finset α)` is an indexed
family of hypergraphs on `U` where `𝒢 u` is `r u`-uniform (`1 ≤ r u ≤ q`), and every `K`-subset
`S ⊆ U` contains some `E ∈ 𝒢 u` for some `u ∈ W`, then for every `t : ℕ` with `q ≤ K + t ≤ #U`,
there exists `u ∈ W` such that `(t + 1) * (#U).choose (r u) ≤ #W * #(𝒢 u) * (K + t).choose (r u)`. -/
lemma exists_index_choose_mul_le_card_of_hitting {α : Type*} [DecidableEq α]
    {W : Finset V} {𝒢 : V → Finset (Finset α)} {r : V → ℕ} {U : Finset α} {K q t : ℕ}
    (hr_pos : ∀ u ∈ W, 1 ≤ r u)
    (hr_le : ∀ u ∈ W, r u ≤ q)
    (h_unif : ∀ u ∈ W, ∀ E ∈ 𝒢 u, E ⊆ U ∧ #E = r u)
    (h_hit : ∀ S ⊆ U, K ≤ #S → ∃ u ∈ W, ∃ E ∈ 𝒢 u, E ⊆ S)
    (hqt : q ≤ K + t) (hKt : K + t ≤ #U) :
    ∃ u ∈ W, (t + 1) * (#U).choose (r u) ≤ #W * #(𝒢 u) * (K + t).choose (r u) := by
  let 𝒢_all := W.biUnion 𝒢
  have h_nonempty : ∀ E ∈ 𝒢_all, E.Nonempty := by
    intro E hE
    rcases mem_biUnion.mp hE with ⟨u, huW, hEu⟩
    rw [← card_pos, (h_unif u huW E hEu).2]
    exact hr_pos u huW
  have h_hit_all : ∀ S ⊆ U, K ≤ #S → ∃ E ∈ 𝒢_all, E ⊆ S := by
    intro S hSU hSK
    rcases h_hit S hSU hSK with ⟨u, huW, E, hEu, hES⟩
    exact ⟨E, mem_biUnion.mpr ⟨u, huW, hEu⟩, hES⟩
  have hW_nonempty : W.Nonempty := by
    rcases h_hit U (Subset.refl U) (by omega) with ⟨u, huW, _⟩
    exact ⟨u, huW⟩
  let 𝒮 := U.powersetCard (K + t)
  have h_lower : (t + 1) * (#U).choose (K + t) ≤ ∑ S ∈ 𝒮, #{E ∈ 𝒢_all | E ⊆ S} := by
    calc (t + 1) * (#U).choose (K + t)
      _ = ∑ _ ∈ 𝒮, (t + 1) := by rw [sum_const, smul_eq_mul, card_powersetCard, mul_comm]
      _ ≤ ∑ S ∈ 𝒮, #{E ∈ 𝒢_all | E ⊆ S} := by
        apply sum_le_sum
        intro S hS
        rcases mem_powersetCard.mp hS with ⟨hSU, hS_card⟩
        exact card_filter_subset_ge_of_hitting h_nonempty h_hit_all t S hSU (by omega)
  have h_sub_sum : ∀ S ∈ 𝒮, #{E ∈ 𝒢_all | E ⊆ S} ≤ ∑ u ∈ W, #{E ∈ 𝒢 u | E ⊆ S} := by
    intro S _
    have h_eq : {E ∈ 𝒢_all | E ⊆ S} = W.biUnion (fun u => {E ∈ 𝒢 u | E ⊆ S}) := by
      ext E
      simp only [𝒢_all, mem_filter, mem_biUnion]
      aesop
    rw [h_eq]
    exact card_biUnion_le
  have h_swap : (∑ S ∈ 𝒮, ∑ u ∈ W, #{E ∈ 𝒢 u | E ⊆ S}) =
      ∑ u ∈ W, ∑ E ∈ 𝒢 u, #{S ∈ 𝒮 | E ⊆ S} := by
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => ?_)
    simp only [card_filter]
    exact sum_comm
  have h_upper_u : ∀ u ∈ W, (∑ E ∈ 𝒢 u, #{S ∈ 𝒮 | E ⊆ S}) ≤
      #(𝒢 u) * (#U - r u).choose (K + t - r u) := by
    intro u huW
    have h_each : ∀ E ∈ 𝒢 u, #{S ∈ 𝒮 | E ⊆ S} ≤ (#U - r u).choose (K + t - r u) := by
      intro E hE
      rcases h_unif u huW E hE with ⟨hEU, hE_card⟩
      have h_card_sdiff : #(U \ E) = #U - r u := by
        rw [card_sdiff_of_subset hEU, hE_card]
      rw [← h_card_sdiff, ← card_powersetCard]
      apply card_le_card_of_injOn (fun S => S \ E)
      · intro S hS
        rw [mem_coe] at hS ⊢
        rcases mem_filter.mp hS with ⟨hS_mem, hES⟩
        rcases mem_powersetCard.mp hS_mem with ⟨hSU, hS_card⟩
        rw [mem_powersetCard]
        refine ⟨sdiff_subset_sdiff hSU (Subset.refl E), ?_⟩
        rw [card_sdiff_of_subset hES, hS_card, hE_card]
      · intro S₁ hS₁ S₂ hS₂ h_eq
        dsimp only at h_eq
        have hES₁ : E ⊆ S₁ := (mem_filter.mp (mem_coe.mp hS₁)).2
        have hES₂ : E ⊆ S₂ := (mem_filter.mp (mem_coe.mp hS₂)).2
        rw [← union_sdiff_of_subset hES₁, ← union_sdiff_of_subset hES₂, h_eq]
    calc (∑ E ∈ 𝒢 u, #{S ∈ 𝒮 | E ⊆ S})
      _ ≤ ∑ _ ∈ 𝒢 u, (#U - r u).choose (K + t - r u) := sum_le_sum h_each
      _ = #(𝒢 u) * (#U - r u).choose (K + t - r u) := by rw [sum_const, smul_eq_mul]
  have h_total : (t + 1) * (#U).choose (K + t) ≤
      ∑ u ∈ W, #(𝒢 u) * (#U - r u).choose (K + t - r u) := by
    calc (t + 1) * (#U).choose (K + t)
      _ ≤ ∑ S ∈ 𝒮, #{E ∈ 𝒢_all | E ⊆ S} := h_lower
      _ ≤ ∑ S ∈ 𝒮, ∑ u ∈ W, #{E ∈ 𝒢 u | E ⊆ S} := sum_le_sum h_sub_sum
      _ = ∑ u ∈ W, ∑ E ∈ 𝒢 u, #{S ∈ 𝒮 | E ⊆ S} := h_swap
      _ ≤ ∑ u ∈ W, #(𝒢 u) * (#U - r u).choose (K + t - r u) := sum_le_sum h_upper_u
  by_contra h_none
  push Not at h_none
  have h_lt_each : ∀ u ∈ W,
      #W * (#(𝒢 u) * (#U - r u).choose (K + t - r u)) <
        (t + 1) * (#U).choose (K + t) := by
    intro u huW
    have h_u := h_none u huW
    have hru_le : r u ≤ K + t := le_trans (hr_le u huW) hqt
    have h_choose_id : (#U).choose (K + t) * (K + t).choose (r u) =
        (#U).choose (r u) * (#U - r u).choose (K + t - r u) :=
      Nat.choose_mul hru_le
    have h_pos_choose : 0 < (K + t).choose (r u) := Nat.choose_pos hru_le
    have h_mul := Nat.mul_lt_mul_of_pos_right h_u (Nat.choose_pos (by omega : K + t - r u ≤ #U - r u))
    have h_lhs : #W * #(𝒢 u) * (K + t).choose (r u) * (#U - r u).choose (K + t - r u) =
        (#W * (#(𝒢 u) * (#U - r u).choose (K + t - r u))) * (K + t).choose (r u) := by ring
    have h_rhs : (t + 1) * (#U).choose (r u) * (#U - r u).choose (K + t - r u) =
        ((t + 1) * (#U).choose (K + t)) * (K + t).choose (r u) := by
      calc (t + 1) * (#U).choose (r u) * (#U - r u).choose (K + t - r u)
        _ = (t + 1) * ((#U).choose (r u) * (#U - r u).choose (K + t - r u)) := by ring
        _ = (t + 1) * ((#U).choose (K + t) * (K + t).choose (r u)) := by rw [← h_choose_id]
        _ = ((t + 1) * (#U).choose (K + t)) * (K + t).choose (r u) := by ring
    rw [h_lhs, h_rhs] at h_mul
    exact lt_of_mul_lt_mul_right h_mul (Nat.zero_le _)
  have h_sum_lt : ∑ u ∈ W, #W * (#(𝒢 u) * (#U - r u).choose (K + t - r u)) <
      ∑ _ ∈ W, (t + 1) * (#U).choose (K + t) :=
    sum_lt_sum_of_nonempty hW_nonempty h_lt_each
  rw [← mul_sum, sum_const, smul_eq_mul] at h_sum_lt
  have h_le_mul := Nat.mul_le_mul_left (#W) h_total
  omega

/-- If `G.Free H` and `ψ : (G.deleteIncidenceSet u₀).Copy H`, then any vertex `z` of `H`
that is adjacent in `H` to `ψ w` for all `w ∈ G.neighborFinset u₀` must already lie in
`(univ.erase u₀).image ψ`. -/
lemma common_neighbor_mem_image_of_copy_deleteIncidenceSet
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {u₀ : V}
    (hH_free : G.Free H) (ψ : (G.deleteIncidenceSet u₀).Copy H)
    {z : W} (hz : ∀ w ∈ G.neighborFinset u₀, H.Adj z (ψ w)) :
    z ∈ (univ.erase u₀).image ψ := by
  by_contra hz_notMem
  let φ_fun : V → W := fun v => if v = u₀ then z else ψ v
  have hφ_ne : ∀ v : V, v ≠ u₀ → φ_fun v = ψ v := fun v hv => if_neg hv
  have hφ_inj : Function.Injective φ_fun := by
    intro a b hab
    by_cases ha : a = u₀ <;> by_cases hb : b = u₀
    · rw [ha, hb]
    · exfalso
      have h1 : φ_fun a = z := if_pos ha
      have h2 : φ_fun b = ψ b := if_neg hb
      exact hz_notMem (mem_image.mpr ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩, h2.symm.trans (hab.symm.trans h1)⟩)
    · exfalso
      have h1 : φ_fun a = ψ a := if_neg ha
      have h2 : φ_fun b = z := if_pos hb
      exact hz_notMem (mem_image.mpr ⟨a, mem_erase.mpr ⟨ha, mem_univ a⟩, h1.symm.trans (hab.trans h2)⟩)
    · rw [hφ_ne a ha, hφ_ne b hb] at hab
      exact ψ.injective hab
  have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ_fun a) (φ_fun b) := by
    intro a b hab
    by_cases ha : a = u₀
    · subst ha
      have hb : b ≠ a := (G.ne_of_adj hab).symm
      simp only [φ_fun, if_pos rfl, if_neg hb]
      exact hz b ((G.mem_neighborFinset a b).mpr hab)
    · by_cases hb : b = u₀
      · subst hb
        simp only [φ_fun, if_neg ha, if_pos rfl]
        exact (hz a ((G.mem_neighborFinset b a).mpr hab.symm)).symm
      · rw [hφ_ne a ha, hφ_ne b hb]
        exact ψ.toHom.map_rel' (deleteIncidenceSet_adj.mpr ⟨hab, ha, hb⟩)
  exact hH_free ⟨{ toHom := { toFun := φ_fun, map_rel' := hφ_hom }, injective' := hφ_inj }⟩

/-- For `α ∈ (1, 2)`, `t = (2 : ℝ) ^ α` satisfies `2 < t < 4`, so `(t - 1) * (4 - t) > 0`
and `16 - t ^ 2 > 0`. -/
lemma two_rpow_bounds_of_mem_Ioo {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    (2 : ℝ) < (2 : ℝ) ^ α ∧ (2 : ℝ) ^ α < 4 := by
  constructor
  · have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα1
    simpa using h
  · have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα2
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rwa [h4] at h

lemma nat_two_mul_rpow (N : ℕ) (α : ℝ) :
    ((2 * N : ℕ) : ℝ) ^ α = (2 : ℝ) ^ α * (N : ℝ) ^ α := by
  push_cast
  exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)

lemma nat_four_mul_rpow (N : ℕ) (α : ℝ) :
    ((4 * N : ℕ) : ℝ) ^ α = ((2 : ℝ) ^ α) ^ 2 * (N : ℝ) ^ α := by
  have h4 : (4 * N : ℕ) = 2 * (2 * N) := by ring
  rw [h4, nat_two_mul_rpow, nat_two_mul_rpow]
  ring

/-- Pure discrete-calculus maximizer lemma on `[N, 4N]` with zero `rpow` terms. -/
lemma exists_interior_max_in_Icc {G : SimpleGraph V} {N : ℕ} (hN_2 : 2 ≤ N)
    (h_mid : 4 * (extremalNumber N G : ℝ) + (extremalNumber (4 * N) G : ℝ) <
      5 * (extremalNumber (2 * N) G : ℝ))
    (h_pos_D : (extremalNumber N G : ℝ) < (extremalNumber (4 * N) G : ℝ))
    (h_small_D : 2 * ((extremalNumber (4 * N) G : ℝ) - (extremalNumber N G : ℝ)) <
      15 * (N : ℝ) ^ 2) :
    ∃ m : ℕ, N + 1 ≤ m ∧ m ≤ 4 * N - 1 ∧
      extremalNumber (m + 1) G - extremalNumber m G ≤
        extremalNumber m G - extremalNumber (m - 1) G ∧
      ((extremalNumber (4 * N) G : ℝ) - (extremalNumber N G : ℝ)) * (2 * (m : ℝ) - 1) ≤
        15 * (N : ℝ) ^ 2 * ((extremalNumber m G - extremalNumber (m - 1) G : ℕ) : ℝ) ∧
      15 * (N : ℝ) ^ 2 * ((extremalNumber (m + 1) G - extremalNumber m G : ℕ) : ℝ) ≤
        ((extremalNumber (4 * N) G : ℝ) - (extremalNumber N G : ℝ)) * (2 * (m : ℝ) + 1) ∧
      (N : ℝ) ^ 2 * (16 * (extremalNumber N G : ℝ) - (extremalNumber (4 * N) G : ℝ)) ≤
        15 * (N : ℝ) ^ 2 * (extremalNumber m G : ℝ) -
          ((extremalNumber (4 * N) G : ℝ) - (extremalNumber N G : ℝ)) * (m : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let D_N : ℝ := (extremalNumber (4 * N) G : ℝ) - (extremalNumber N G : ℝ)
  let Ψ : ℕ → ℝ := fun m => 15 * (N : ℝ) ^ 2 * (extremalNumber m G : ℝ) - D_N * (m : ℝ) ^ 2
  have hΨ_ends : Ψ (4 * N) = Ψ N := by
    dsimp [Ψ, D_N]
    push_cast
    ring
  have hΨ_mid : Ψ (2 * N) - Ψ N =
      3 * (N : ℝ) ^ 2 * (5 * (extremalNumber (2 * N) G : ℝ) -
        (extremalNumber (4 * N) G : ℝ) - 4 * (extremalNumber N G : ℝ)) := by
    dsimp [Ψ, D_N]
    push_cast
    ring
  have hΨ_gt : Ψ N < Ψ (2 * N) := by
    have h_sub_pos : 0 < 5 * (extremalNumber (2 * N) G : ℝ) -
        (extremalNumber (4 * N) G : ℝ) - 4 * (extremalNumber N G : ℝ) := by linarith
    have h_diff : 0 < Ψ (2 * N) - Ψ N := by
      rw [hΨ_mid]
      positivity
    linarith
  have h_nonempty : (Finset.Icc N (4 * N)).Nonempty := by
    rw [Finset.nonempty_Icc]
    omega
  rcases Finset.exists_max_image (Finset.Icc N (4 * N)) Ψ h_nonempty with ⟨m, hm_mem, hm_max⟩
  have hm_Icc : N ≤ m ∧ m ≤ 4 * N := Finset.mem_Icc.mp hm_mem
  have h2N_mem : 2 * N ∈ Finset.Icc N (4 * N) := by
    rw [Finset.mem_Icc]
    omega
  have hm_ge_2N : Ψ (2 * N) ≤ Ψ m := hm_max (2 * N) h2N_mem
  have hm_ne_N : m ≠ N := by
    intro h_eq
    rw [h_eq] at hm_ge_2N
    linarith
  have hm_ne_4N : m ≠ 4 * N := by
    intro h_eq
    rw [h_eq, hΨ_ends] at hm_ge_2N
    linarith
  have hm_low : N + 1 ≤ m := by omega
  have hm_high : m ≤ 4 * N - 1 := by omega
  have hm_sub_mem : m - 1 ∈ Finset.Icc N (4 * N) := by
    rw [Finset.mem_Icc]
    omega
  have hm_add_mem : m + 1 ∈ Finset.Icc N (4 * N) := by
    rw [Finset.mem_Icc]
    omega
  have h_max_sub : Ψ (m - 1) ≤ Ψ m := hm_max (m - 1) hm_sub_mem
  have h_max_add : Ψ (m + 1) ≤ Ψ m := hm_max (m + 1) hm_add_mem
  have hm_sub_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm_add_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    push_cast; rfl
  have h_step_low : D_N * (2 * (m : ℝ) - 1) ≤
      15 * (N : ℝ) ^ 2 * ((extremalNumber m G : ℝ) - (extremalNumber (m - 1) G : ℝ)) := by
    have h_alg : Ψ m - Ψ (m - 1) =
        15 * (N : ℝ) ^ 2 * ((extremalNumber m G : ℝ) - (extremalNumber (m - 1) G : ℝ)) -
          D_N * (2 * (m : ℝ) - 1) := by
      dsimp [Ψ]
      rw [hm_sub_cast]
      ring
    linarith
  have h_step_high :
      15 * (N : ℝ) ^ 2 * ((extremalNumber (m + 1) G : ℝ) - (extremalNumber m G : ℝ)) ≤
        D_N * (2 * (m : ℝ) + 1) := by
    have h_alg : Ψ m - Ψ (m + 1) =
        D_N * (2 * (m : ℝ) + 1) -
          15 * (N : ℝ) ^ 2 * ((extremalNumber (m + 1) G : ℝ) - (extremalNumber m G : ℝ)) := by
      dsimp [Ψ]
      rw [hm_add_cast]
      ring
    linarith
  have h_mono_sub : extremalNumber (m - 1) G ≤ extremalNumber m G := by
    have h_pos_step : 0 < D_N * (2 * (m : ℝ) - 1) := by
      have hD_pos : 0 < D_N := sub_pos.mpr h_pos_D
      have hm1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      positivity
    have h_15N2_pos : 0 < 15 * (N : ℝ) ^ 2 := by positivity
    have h_diff_pos : 0 < (extremalNumber m G : ℝ) - (extremalNumber (m - 1) G : ℝ) := by
      nlinarith
    exact_mod_cast le_of_lt (sub_pos.mp h_diff_pos)
  have h_second_diff_lt :
      ((extremalNumber (m + 1) G : ℝ) - (extremalNumber m G : ℝ)) -
        ((extremalNumber m G : ℝ) - (extremalNumber (m - 1) G : ℝ)) < 1 := by
    have h_comb :
        15 * (N : ℝ) ^ 2 * (((extremalNumber (m + 1) G : ℝ) - (extremalNumber m G : ℝ)) -
          ((extremalNumber m G : ℝ) - (extremalNumber (m - 1) G : ℝ))) ≤ 2 * D_N := by
      linarith
    have h_15N2_pos : 0 < 15 * (N : ℝ) ^ 2 := by positivity
    have h_2D : 2 * D_N < 15 * (N : ℝ) ^ 2 := h_small_D
    nlinarith
  have h_step_le_nat :
      extremalNumber (m + 1) G - extremalNumber m G ≤
        extremalNumber m G - extremalNumber (m - 1) G := by
    by_contra h_gt
    have h_mono_add : extremalNumber m G ≤ extremalNumber (m + 1) G := by omega
    have h_ge_one :
        ((extremalNumber m G - extremalNumber (m - 1) G : ℕ) : ℝ) + 1 ≤
          ((extremalNumber (m + 1) G - extremalNumber m G : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (extremalNumber m G - extremalNumber (m - 1) G) + 1 ≤
        extremalNumber (m + 1) G - extremalNumber m G)
    rw [Nat.cast_sub h_mono_add, Nat.cast_sub h_mono_sub] at h_ge_one
    linarith
  refine ⟨m, hm_low, hm_high, h_step_le_nat, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub h_mono_sub]
    exact h_step_low
  · by_cases h_mono_add : extremalNumber m G ≤ extremalNumber (m + 1) G
    · rw [Nat.cast_sub h_mono_add]
      exact h_step_high
    · have h_zero : extremalNumber (m + 1) G - extremalNumber m G = 0 := by omega
      rw [h_zero, Nat.cast_zero, mul_zero]
      have hD_pos : 0 < D_N := sub_pos.mpr h_pos_D
      positivity
  · have h_ge_N : Ψ N ≤ Ψ m := le_trans (le_of_lt hΨ_gt) hm_ge_2N
    have hΨ_N : Ψ N = (N : ℝ) ^ 2 * (16 * (extremalNumber N G : ℝ) - (extremalNumber (4 * N) G : ℝ)) := by
      dsimp [Ψ, D_N]
      ring
    linarith

/-- Helper algebraic inequality for the `[N, 4N]` scale selection bounds with zero `rpow` terms. -/
lemma scale_selection_algebra_helper
    {t c ε A N_real m_real exN ex2N ex4N exm step_low step_high : ℝ}
    (ht_gt : 2 < t) (ht_lt : t < 4) (hc : 0 < c) (hA : 0 < A) (hN : 2 ≤ N_real)
    (hε1 : ε ≤ 1 / 8)
    (hε2 : ε * (2 * (4 + 5 * t + t ^ 2)) ≤ (t - 1) * (4 - t))
    (hε3 : ε * (2 * (16 + t ^ 2)) ≤ 16 - t ^ 2)
    (h_exN1 : (1 - ε) * (c * A) ≤ exN) (h_exN2 : exN ≤ (1 + ε) * (c * A))
    (h_ex2N1 : (1 - ε) * (c * (t * A)) ≤ ex2N)
    (h_ex4N1 : (1 - ε) * (c * (t ^ 2 * A)) ≤ ex4N) (h_ex4N2 : ex4N ≤ (1 + ε) * (c * (t ^ 2 * A)))
    (h_large1 : (4 * c * t ^ 2 + 1) * A ≤ N_real ^ 2)
    (h_large2 : 16 * t ^ 2 ≤ (16 - t ^ 2) * N_real) :
    4 * exN + ex4N < 5 * ex2N ∧
    exN < ex4N ∧
    2 * (ex4N - exN) < 15 * N_real ^ 2 ∧
    (∀ (_ : N_real + 1 ≤ m_real) (_ : m_real ≤ 4 * N_real)
       (_ : (ex4N - exN) * (2 * m_real - 1) ≤ 15 * N_real ^ 2 * step_low)
       (_ : 15 * N_real ^ 2 * step_high ≤ (ex4N - exN) * (2 * m_real + 1))
       (_ : N_real ^ 2 * (16 * exN - ex4N) ≤ 15 * N_real ^ 2 * exm - (ex4N - exN) * m_real ^ 2),
      ((t ^ 2 - 1) * c / 15) * A ≤ N_real * step_low ∧
      N_real * step_high ≤ (2 * t ^ 2 * c) * A ∧
      m_real * step_high + ((16 - t ^ 2) * c / 30) * A ≤ 2 * exm) := by
  have h_t2_gt : 4 < t ^ 2 := by nlinarith [ht_gt]
  have h_t2_lt : t ^ 2 < 16 := by nlinarith [ht_gt, ht_lt]
  have h_quad_pos : 0 < (t - 1) * (4 - t) := by nlinarith [ht_gt, ht_lt]
  have h_cA_pos : 0 < c * A := mul_pos hc hA
  have h_mid : 4 * exN + ex4N < 5 * ex2N := by
    have h_lin : 5 * ((1 - ε) * (c * (t * A))) - (1 + ε) * (c * (t ^ 2 * A)) -
        4 * ((1 + ε) * (c * A)) ≤ 5 * ex2N - ex4N - 4 * exN := by
      linarith [h_exN2, h_ex2N1, h_ex4N2]
    have h_id : 5 * ((1 - ε) * (c * (t * A))) - (1 + ε) * (c * (t ^ 2 * A)) -
        4 * ((1 + ε) * (c * A)) =
        ((t - 1) * (4 - t) - ε * (4 + 5 * t + t ^ 2)) * (c * A) := by ring
    have h_pos_coef : 0 < (t - 1) * (4 - t) - ε * (4 + 5 * t + t ^ 2) := by
      linarith [h_quad_pos, hε2]
    have h_pos_prod : 0 < ((t - 1) * (4 - t) - ε * (4 + 5 * t + t ^ 2)) * (c * A) :=
      mul_pos h_pos_coef h_cA_pos
    linarith [h_lin, h_id, h_pos_prod]
  have hD_low : ((t ^ 2 - 1) / 2) * (c * A) ≤ ex4N - exN := by
    have h_lin : (1 - ε) * (c * (t ^ 2 * A)) - (1 + ε) * (c * A) ≤ ex4N - exN := by
      linarith [h_ex4N1, h_exN2]
    have h_id : (1 - ε) * (c * (t ^ 2 * A)) - (1 + ε) * (c * A) =
        ((t ^ 2 - 1) - ε * (t ^ 2 + 1)) * (c * A) := by ring
    have h_coef : (t ^ 2 - 1) / 2 ≤ (t ^ 2 - 1) - ε * (t ^ 2 + 1) := by
      nlinarith [h_t2_gt, hε1]
    have h_mul := mul_le_mul_of_nonneg_right h_coef (le_of_lt h_cA_pos)
    linarith [h_lin, h_id, h_mul]
  have hD_high : ex4N - exN ≤ 2 * t ^ 2 * (c * A) := by
    have h_exN_nn : 0 ≤ exN := by
      have : 0 ≤ (1 - ε) * (c * A) := mul_nonneg (by linarith [hε1]) (le_of_lt h_cA_pos)
      linarith [h_exN1, this]
    have h_id : (1 + ε) * (c * (t ^ 2 * A)) = (1 + ε) * t ^ 2 * (c * A) := by ring
    have h_coef : (1 + ε) * t ^ 2 ≤ 2 * t ^ 2 := by nlinarith [h_t2_gt, hε1]
    have h_mul := mul_le_mul_of_nonneg_right h_coef (le_of_lt h_cA_pos)
    linarith [h_ex4N2, h_exN_nn, h_id, h_mul]
  have h_pos_D : exN < ex4N := by
    have h_pos_coef : 0 < (t ^ 2 - 1) / 2 := by linarith [h_t2_gt]
    have h_pos_prod : 0 < ((t ^ 2 - 1) / 2) * (c * A) := mul_pos h_pos_coef h_cA_pos
    linarith [hD_low, h_pos_prod]
  have h_small_D : 2 * (ex4N - exN) < 15 * N_real ^ 2 := by
    have h_id : 2 * (2 * t ^ 2 * (c * A)) + A = (4 * c * t ^ 2 + 1) * A := by ring
    have hN2_ge : (N_real : ℝ) ^ 2 ≥ 0 := sq_nonneg N_real
    linarith [hD_high, h_large1, h_id, hA, hN2_ge]
  refine ⟨h_mid, h_pos_D, h_small_D, ?_⟩
  intro hm_low hm_high h1 h2 h3
  have hN_pos : 0 < N_real := by linarith [hN]
  have h_16_low : ((16 - t ^ 2) / 2) * (c * A) ≤ 16 * exN - ex4N := by
    have h_lin : 16 * ((1 - ε) * (c * A)) - (1 + ε) * (c * (t ^ 2 * A)) ≤ 16 * exN - ex4N := by
      linarith [h_exN1, h_ex4N2]
    have h_id : 16 * ((1 - ε) * (c * A)) - (1 + ε) * (c * (t ^ 2 * A)) =
        ((16 - t ^ 2) - ε * (16 + t ^ 2)) * (c * A) := by ring
    have h_coef : (16 - t ^ 2) / 2 ≤ (16 - t ^ 2) - ε * (16 + t ^ 2) := by
      linarith [hε3]
    have h_mul := mul_le_mul_of_nonneg_right h_coef (le_of_lt h_cA_pos)
    linarith [h_lin, h_id, h_mul]
  refine ⟨?_, ?_, ?_⟩
  · have h_m_ge : 2 * N_real ≤ 2 * m_real - 1 := by linarith [hm_low]
    have h_D_nn : 0 ≤ ex4N - exN := by linarith [h_pos_D]
    have h_prod1 : (ex4N - exN) * (2 * N_real) ≤ (ex4N - exN) * (2 * m_real - 1) :=
      mul_le_mul_of_nonneg_left h_m_ge h_D_nn
    have h_prod2 : (((t ^ 2 - 1) / 2) * (c * A)) * (2 * N_real) ≤ (ex4N - exN) * (2 * N_real) :=
      mul_le_mul_of_nonneg_right hD_low (by linarith [hN_pos])
    have h_comb : N_real * (((t ^ 2 - 1) * c) * A) ≤ N_real * (15 * (N_real * step_low)) := by
      linarith [h1, h_prod1, h_prod2]
    have h_cancel := le_of_mul_le_mul_left h_comb hN_pos
    linarith [h_cancel]
  · have h_m_le : 2 * m_real + 1 ≤ 9 * N_real := by linarith [hm_high, hN]
    have h_D_nn : 0 ≤ ex4N - exN := by linarith [h_pos_D]
    have h_prod1 : (ex4N - exN) * (2 * m_real + 1) ≤ (ex4N - exN) * (9 * N_real) :=
      mul_le_mul_of_nonneg_left h_m_le h_D_nn
    have h_prod2 : (ex4N - exN) * (9 * N_real) ≤ (2 * t ^ 2 * (c * A)) * (9 * N_real) :=
      mul_le_mul_of_nonneg_right hD_high (by linarith [hN_pos])
    have h_comb : N_real * (15 * (N_real * step_high)) ≤ N_real * (18 * t ^ 2 * c * A) := by
      linarith [h2, h_prod1, h_prod2]
    have h_cancel := le_of_mul_le_mul_left h_comb hN_pos
    have h_18_le_30 : 18 * t ^ 2 * c * A ≤ 30 * t ^ 2 * c * A := by
      have : 0 ≤ t ^ 2 * c * A := by positivity
      linarith
    linarith [h_cancel, h_18_le_30]
  · have hm_pos : 0 < m_real := by linarith [hN_pos, hm_low]
    have h_mul_m := mul_le_mul_of_nonneg_left h2 (le_of_lt hm_pos)
    have h_D_nn : 0 ≤ ex4N - exN := by linarith [h_pos_D]
    have h_m_D1 : (ex4N - exN) * m_real ≤ (ex4N - exN) * (4 * N_real) :=
      mul_le_mul_of_nonneg_left hm_high h_D_nn
    have h_m_D2 : (ex4N - exN) * (4 * N_real) ≤ (2 * t ^ 2 * (c * A)) * (4 * N_real) :=
      mul_le_mul_of_nonneg_right hD_high (by linarith [hN_pos])
    have h_N2_pos : 0 < N_real ^ 2 := sq_pos_of_pos hN_pos
    have h_16_N2 : N_real ^ 2 * (((16 - t ^ 2) / 2) * (c * A)) ≤
        N_real ^ 2 * (16 * exN - ex4N) :=
      mul_le_mul_of_nonneg_left h_16_low (le_of_lt h_N2_pos)
    have h_4N_le : (2 * t ^ 2 * (c * A)) * (4 * N_real) ≤
        N_real ^ 2 * (((16 - t ^ 2) / 2) * (c * A)) := by
      have h_mul_CA := mul_le_mul_of_nonneg_right h_large2 (le_of_lt (mul_pos h_cA_pos hN_pos))
      linarith [h_mul_CA]
    have h_comb : N_real ^ 2 * (15 * (m_real * step_high + ((16 - t ^ 2) * c / 30) * A)) ≤
        N_real ^ 2 * (15 * (2 * exm)) := by
      linarith [h_mul_m, h3, h_m_D1, h_m_D2, h_16_N2, h_4N_le]
    have h_cancel := le_of_mul_le_mul_left h_comb h_N2_pos
    linarith [h_cancel]

/-- Discrete-Calculus Scale Selection Lemma on `[N, 4N]`:
Given `extremalNumber n G ~ c * n ^ α` with `1 < α < 2` and `0 < c`, there exist positive
constants `c₁, c₂, η₀ > 0` and a threshold `N₁` such that for every `N ≥ N₁`, there is an
interior scale `m_* ∈ [N + 1, 4 * N - 1]` satisfying:
1. `extremalNumber (m_* + 1) G - extremalNumber m_* G ≤ extremalNumber m_* G - extremalNumber (m_* - 1) G`,
2. `c₁ * (N : ℝ) ^ (α - 1) ≤ (extremalNumber m_* G - extremalNumber (m_* - 1) G : ℕ)`,
3. `((extremalNumber (m_* + 1) G - extremalNumber m_* G : ℕ) : ℝ) ≤ c₂ * (N : ℝ) ^ (α - 1)`,
4. `(m_* : ℝ) * ((extremalNumber (m_* + 1) G - extremalNumber m_* G : ℕ) : ℝ) + η₀ * (N : ℝ) ^ α ≤ 2 * (extremalNumber m_* G : ℝ)`. -/
lemma exists_good_scale_in_Icc
    {G : SimpleGraph V} {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c)
    (h_equiv : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ (c₁ c₂ η₀ : ℝ) (N₁ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < η₀ ∧
      ∀ N ≥ N₁, ∃ m : ℕ, N + 1 ≤ m ∧ m ≤ 4 * N - 1 ∧
        extremalNumber (m + 1) G - extremalNumber m G ≤
          extremalNumber m G - extremalNumber (m - 1) G ∧
        c₁ * (N : ℝ) ^ (α - 1) ≤ ((extremalNumber m G - extremalNumber (m - 1) G : ℕ) : ℝ) ∧
        ((extremalNumber (m + 1) G - extremalNumber m G : ℕ) : ℝ) ≤ c₂ * (N : ℝ) ^ (α - 1) ∧
        (m : ℝ) * ((extremalNumber (m + 1) G - extremalNumber m G : ℕ) : ℝ) +
          η₀ * (N : ℝ) ^ α ≤ 2 * (extremalNumber m G : ℝ) := by
  obtain ⟨t, ht_def, ht_gt, ht_lt⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ α ∧ 2 < t ∧ t < 4 := by
    rcases two_rpow_bounds_of_mem_Ioo hα1 hα2 with ⟨h1, h2⟩
    exact ⟨(2 : ℝ) ^ α, rfl, h1, h2⟩
  have h_quad_pos : 0 < (t - 1) * (4 - t) := by nlinarith [ht_gt, ht_lt]
  have h_t2_gt : 4 < t ^ 2 := by nlinarith [ht_gt]
  have h_t2_lt : t ^ 2 < 16 := by nlinarith [ht_gt, ht_lt]
  have h_16_pos : 0 < 16 - t ^ 2 := by linarith [h_t2_lt]
  obtain ⟨ε, hε_pos, hε1, hε2_div, hε3_div⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧
        ε ≤ (t - 1) * (4 - t) / (2 * (4 + 5 * t + t ^ 2)) ∧
        ε ≤ (16 - t ^ 2) / (2 * (16 + t ^ 2)) := by
    let ε₀ := min ((1 : ℝ) / 8)
      (min ((t - 1) * (4 - t) / (2 * (4 + 5 * t + t ^ 2)))
        ((16 - t ^ 2) / (2 * (16 + t ^ 2))))
    refine ⟨ε₀, lt_min (by norm_num) (lt_min (by positivity) (by positivity)),
      min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hε2 : ε * (2 * (4 + 5 * t + t ^ 2)) ≤ (t - 1) * (4 - t) := by
    have h_pos : 0 < 2 * (4 + 5 * t + t ^ 2) := by positivity
    exact (le_div_iff₀ h_pos).mp hε2_div
  have hε3 : ε * (2 * (16 + t ^ 2)) ≤ 16 - t ^ 2 := by
    have h_pos : 0 < 2 * (16 + t ^ 2) := by positivity
    exact (le_div_iff₀ h_pos).mp hε3_div
  rcases exists_nat_extremalNumber_sandwich hc h_equiv hε_pos with ⟨N₀, hN₀⟩
  have h_2_sub_pos : 0 < 2 - α := by linarith [hα2]
  have h_rpow_top : Tendsto (fun x : ℝ => x ^ (2 - α)) atTop atTop :=
    tendsto_rpow_atTop h_2_sub_pos
  have h_nat_top : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h_ev1 : ∀ᶠ N : ℕ in atTop, 4 * c * t ^ 2 + 1 ≤ (N : ℝ) ^ (2 - α) :=
    (h_rpow_top.comp h_nat_top).eventually_ge_atTop _
  have h_ev2 : ∀ᶠ N : ℕ in atTop, 16 * t ^ 2 / (16 - t ^ 2) ≤ (N : ℝ) :=
    h_nat_top.eventually_ge_atTop _
  rw [eventually_atTop] at h_ev1 h_ev2
  rcases h_ev1 with ⟨N₂, hN₂⟩
  rcases h_ev2 with ⟨N₃, hN₃⟩
  have hc₁_pos : 0 < (t ^ 2 - 1) * c / 15 := by
    have : 0 < t ^ 2 - 1 := by linarith [h_t2_gt]
    positivity
  have hc₂_pos : 0 < 2 * t ^ 2 * c := by positivity
  have hη₀_pos : 0 < (16 - t ^ 2) * c / 30 := by positivity
  refine ⟨(t ^ 2 - 1) * c / 15, 2 * t ^ 2 * c, (16 - t ^ 2) * c / 30,
    max (max N₀ N₂) (max N₃ 2), hc₁_pos, hc₂_pos, hη₀_pos, ?_⟩
  intro N hN
  have hN_N₀ : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_N₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_N₃ : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_2 : 2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_real_2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_2
  obtain ⟨A, hA_def, hA_pos⟩ : ∃ A : ℝ, A = (N : ℝ) ^ α ∧ 0 < A :=
    ⟨(N : ℝ) ^ α, rfl, Real.rpow_pos_of_pos hN_pos α⟩
  have h_exN := hN₀ N hN_N₀
  have h_ex2N := hN₀ (2 * N) (by omega)
  have h_ex4N := hN₀ (4 * N) (by omega)
  rw [nat_two_mul_rpow, ← ht_def, ← hA_def] at h_ex2N
  rw [nat_four_mul_rpow, ← ht_def, ← hA_def] at h_ex4N
  rw [← hA_def] at h_exN
  have h_large1 : (4 * c * t ^ 2 + 1) * A ≤ (N : ℝ) ^ 2 := by
    have h_pow_id : A * (N : ℝ) ^ (2 - α) = (N : ℝ) ^ 2 := by
      rw [hA_def, ← Real.rpow_add hN_pos]
      have h_add : α + (2 - α) = 2 := by ring
      rw [h_add, Real.rpow_two]
    have h_b := hN₂ N hN_N₂
    have h_mul := mul_le_mul_of_nonneg_left h_b (le_of_lt hA_pos)
    linarith [h_pow_id, h_mul]
  have h_large2 : 16 * t ^ 2 ≤ (16 - t ^ 2) * (N : ℝ) := by
    have h_b := (div_le_iff₀ h_16_pos).mp (hN₃ N hN_N₃)
    linarith [h_b]
  have h_alg0 := @scale_selection_algebra_helper t c ε A (N : ℝ) 0
    (extremalNumber N G : ℝ) (extremalNumber (2 * N) G : ℝ) (extremalNumber (4 * N) G : ℝ) 0 0 0
    ht_gt ht_lt hc hA_pos hN_real_2 hε1 hε2 hε3
    h_exN.1 h_exN.2 h_ex2N.1 h_ex4N.1 h_ex4N.2 h_large1 h_large2
  rcases exists_interior_max_in_Icc hN_2 h_alg0.1 h_alg0.2.1 h_alg0.2.2.1 with
    ⟨m, hm_low, hm_high, h_step_le, h1, h2, h3⟩
  have hm_low_real : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_low
  have hm_high_real : (m : ℝ) ≤ 4 * (N : ℝ) := by
    have : m ≤ 4 * N := by omega
    exact_mod_cast this
  have h_alg := (@scale_selection_algebra_helper t c ε A (N : ℝ) (m : ℝ)
    (extremalNumber N G : ℝ) (extremalNumber (2 * N) G : ℝ) (extremalNumber (4 * N) G : ℝ)
    (extremalNumber m G : ℝ)
    ((extremalNumber m G - extremalNumber (m - 1) G : ℕ) : ℝ)
    ((extremalNumber (m + 1) G - extremalNumber m G : ℕ) : ℝ)
    ht_gt ht_lt hc hA_pos hN_real_2 hε1 hε2 hε3
    h_exN.1 h_exN.2 h_ex2N.1 h_ex4N.1 h_ex4N.2 h_large1 h_large2).2.2.2
    hm_low_real hm_high_real h1 h2 h3
  have hA_split : A = (N : ℝ) * (N : ℝ) ^ (α - 1) := by
    rw [hA_def]
    have h_add := Real.rpow_add hN_pos 1 (α - 1)
    have h_eq : (1 : ℝ) + (α - 1) = α := by ring
    rw [h_eq, Real.rpow_one] at h_add
    exact h_add
  refine ⟨m, hm_low, hm_high, h_step_le, ?_, ?_, ?_⟩
  · have h_b1 := h_alg.1
    rw [hA_split] at h_b1
    have h_rew : (N : ℝ) * (((t ^ 2 - 1) * c / 15) * (N : ℝ) ^ (α - 1)) ≤
        (N : ℝ) * ((extremalNumber m G - extremalNumber (m - 1) G : ℕ) : ℝ) := by
      linarith [h_b1]
    exact le_of_mul_le_mul_left h_rew hN_pos
  · have h_b2 := h_alg.2.1
    rw [hA_split] at h_b2
    have h_rew : (N : ℝ) * ((extremalNumber (m + 1) G - extremalNumber m G : ℕ) : ℝ) ≤
        (N : ℝ) * ((2 * t ^ 2 * c) * (N : ℝ) ^ (α - 1)) := by
      linarith [h_b2]
    exact le_of_mul_le_mul_left h_rew hN_pos
  · rw [← hA_def]
    exact h_alg.2.2

/-- If `G ≠ ⊥`, then for every `m : ℕ` there exists a `G`-free graph `H` on `Fin m` with
`#H.edgeFinset = extremalNumber m G`. -/
lemma exists_extremal_graph_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) (m : ℕ) :
    ∃ H : SimpleGraph (Fin m), ∃ _ : DecidableRel H.Adj,
      G.Free H ∧ #H.edgeFinset = extremalNumber m G := by
  obtain ⟨H, hDec, hExt⟩ := exists_isExtremal_free (V := Fin m) hG
  rw [isExtremal_free_iff, Fintype.card_fin] at hExt
  exact ⟨H, hDec, hExt.1, hExt.2⟩

/-- If `0 < #G.edgeFinset`, then for every `m : ℕ` there exists a `G`-free graph `H` on `Fin m`
with `#H.edgeFinset = extremalNumber m G` and minimum degree at least
`extremalNumber m G - extremalNumber (m - 1) G`. -/
lemma exists_extremal_graph_of_card_edgeFinset_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : 0 < #G.edgeFinset) (m : ℕ) :
    ∃ H : SimpleGraph (Fin m), ∃ _ : DecidableRel H.Adj,
      G.Free H ∧ #H.edgeFinset = extremalNumber m G ∧
      ∀ v : Fin m, extremalNumber m G - extremalNumber (m - 1) G ≤ H.degree v := by
  have hG_ne : G ≠ ⊥ := by
    intro h_bot
    subst h_bot
    simp at hG
  obtain ⟨H, hDec, hH_free, hH_edges⟩ := exists_extremal_graph_of_ne_bot hG_ne m
  refine ⟨H, hDec, hH_free, hH_edges, fun v => ?_⟩
  rw [← hH_edges]
  exact sub_extremalNumber_le_degree hH_free v

/-- Bundled Good-Scale Extremal Graph Existence Theorem:
Given `extremalNumber n G ~ c * n ^ α` with `1 < α < 2`, `0 < c`, and `0 < #G.edgeFinset`,
there exist `c₁, c₂, η₀ > 0` and `N₁ : ℕ` such that for every `N ≥ N₁`, there is an interior scale
`m ∈ [N + 1, 4 * N - 1]` and an extremal `G`-free graph `H : SimpleGraph (Fin m)` satisfying all
four discrete-calculus step bounds and minimum degree bound. -/
lemma exists_good_scale_extremal_graph
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : 0 < #G.edgeFinset)
    {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c)
    (h_equiv : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ (c₁ c₂ η₀ : ℝ) (N₁ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < η₀ ∧
      ∀ N ≥ N₁, ∃ m : ℕ, N + 1 ≤ m ∧ m ≤ 4 * N - 1 ∧
        extremalNumber (m + 1) G - extremalNumber m G ≤
          extremalNumber m G - extremalNumber (m - 1) G ∧
        c₁ * (N : ℝ) ^ (α - 1) ≤ ((extremalNumber m G - extremalNumber (m - 1) G : ℕ) : ℝ) ∧
        ((extremalNumber (m + 1) G - extremalNumber m G : ℕ) : ℝ) ≤ c₂ * (N : ℝ) ^ (α - 1) ∧
        (m : ℝ) * ((extremalNumber (m + 1) G - extremalNumber m G : ℕ) : ℝ) +
          η₀ * (N : ℝ) ^ α ≤ 2 * (extremalNumber m G : ℝ) ∧
        ∃ H : SimpleGraph (Fin m), ∃ _ : DecidableRel H.Adj,
          G.Free H ∧ #H.edgeFinset = extremalNumber m G ∧
          ∀ v : Fin m, extremalNumber m G - extremalNumber (m - 1) G ≤ H.degree v := by
  rcases exists_good_scale_in_Icc hα1 hα2 hc h_equiv with
    ⟨c₁, c₂, η₀, N₁, hc₁, hc₂, hη₀, h_scale⟩
  refine ⟨c₁, c₂, η₀, N₁, hc₁, hc₂, hη₀, fun N hN => ?_⟩
  rcases h_scale N hN with ⟨m, hm1, hm2, h_step, hb1, hb2, hb3⟩
  exact ⟨m, hm1, hm2, h_step, hb1, hb2, hb3,
    exists_extremal_graph_of_card_edgeFinset_pos hG m⟩

end Erdos713
