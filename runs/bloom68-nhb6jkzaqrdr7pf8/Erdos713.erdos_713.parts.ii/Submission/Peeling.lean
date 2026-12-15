import FormalConjecturesUtil
import Submission.Basic

/-!
# Fixed-Type Edge-Peeling and 2-Core Reduction for Erdős Problem 713
-/

open Filter SimpleGraph Asymptotics Topology Finset

set_option linter.unusedSectionVars false

namespace Erdos713

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting the incidence set of `x` makes `x` have degree `0`. -/
lemma degree_deleteIncidenceSet_self (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.deleteIncidenceSet x).degree x = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
  intro y
  simp [deleteIncidenceSet_adj]

/-- Deleting the incidence set of `x` does not increase the degree of any vertex `y`. -/
lemma degree_deleteIncidenceSet_le (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.deleteIncidenceSet x).degree y ≤ G.degree y :=
  degree_le_of_le (deleteIncidenceSet_le G x)

/-- The set of vertices of positive degree strictly shrinks when we apply `deleteIncidenceSet x`
at a vertex `x` with `0 < G.degree x`. -/
lemma card_pos_degree_deleteIncidenceSet_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V} (hx : 0 < G.degree x) :
    #(univ.filter (fun v => 0 < (G.deleteIncidenceSet x).degree v)) <
      #(univ.filter (fun v => 0 < G.degree v)) := by
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ v, lt_of_lt_of_le hv.2 (degree_deleteIncidenceSet_le G x v)⟩
  · intro h_eq
    have hx_in : x ∈ univ.filter (fun v => 0 < G.degree v) :=
      mem_filter.mpr ⟨mem_univ x, hx⟩
    rw [← h_eq, mem_filter] at hx_in
    have h0 := degree_deleteIncidenceSet_self G x
    omega

/-- Auxiliary induction for peeling vertices of degree `< d`. -/
lemma exists_le_degree_zero_or_ge_aux (d : ℕ) :
    ∀ (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      #(univ.filter (fun v => 0 < H.degree v)) ≤ k →
      ∃ H_core : SimpleGraph V, ∃ _ : DecidableRel H_core.Adj,
        H_core ≤ H ∧
        (∀ v : V, H_core.degree v = 0 ∨ d ≤ H_core.degree v) ∧
        #H.edgeFinset ≤ #H_core.edgeFinset + d * k
  | 0, H, _, hk => by
    refine ⟨H, inferInstance, le_rfl, ?_, by simp⟩
    intro v
    left
    have h_empty : univ.filter (fun v => 0 < H.degree v) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    by_contra hv
    have hv_in : v ∈ univ.filter (fun v => 0 < H.degree v) :=
      mem_filter.mpr ⟨mem_univ v, Nat.pos_of_ne_zero hv⟩
    rw [h_empty] at hv_in
    exact notMem_empty v hv_in
  | k + 1, H, _, hk => by
    by_cases h_bad : ∃ x : V, 0 < H.degree x ∧ H.degree x < d
    · rcases h_bad with ⟨x, hx_pos, hx_lt⟩
      have hk' : #(univ.filter (fun v => 0 < (H.deleteIncidenceSet x).degree v)) ≤ k := by
        have h_lt := card_pos_degree_deleteIncidenceSet_lt H hx_pos
        omega
      obtain ⟨H_core, hDec, h_le, h_deg, h_edges⟩ :=
        exists_le_degree_zero_or_ge_aux d k (H.deleteIncidenceSet x) hk'
      refine ⟨H_core, hDec, h_le.trans (deleteIncidenceSet_le H x), h_deg, ?_⟩
      have h_del := card_edgeFinset_deleteIncidenceSet H x
      have h_deg_le : H.degree x ≤ #H.edgeFinset := degree_le_card_edgeFinset H x
      calc #H.edgeFinset
        _ = #(H.deleteIncidenceSet x).edgeFinset + H.degree x := by omega
        _ ≤ (#H_core.edgeFinset + d * k) + d := by omega
        _ = #H_core.edgeFinset + d * (k + 1) := by ring
    · refine ⟨H, inferInstance, le_rfl, ?_, by omega⟩
      intro v
      by_cases hv : H.degree v = 0
      · exact Or.inl hv
      · right
        by_contra h_lt
        exact h_bad ⟨v, Nat.pos_of_ne_zero hv, Nat.lt_of_not_le h_lt⟩

/-- Every finite graph `H : SimpleGraph V` contains a spanning subgraph `H_core ≤ H`
in which every vertex has degree `0` or degree `≥ d`, obtained by deleting at most
`d * Fintype.card V` edges. -/
lemma exists_le_degree_zero_or_ge (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) :
    ∃ H_core : SimpleGraph V, ∃ _ : DecidableRel H_core.Adj,
      H_core ≤ H ∧
      (∀ v : V, H_core.degree v = 0 ∨ d ≤ H_core.degree v) ∧
      #H.edgeFinset ≤ #H_core.edgeFinset + d * Fintype.card V := by
  have hk : #(univ.filter (fun v => 0 < H.degree v)) ≤ Fintype.card V :=
    card_filter_le _ _
  exact exists_le_degree_zero_or_ge_aux d (Fintype.card V) H hk

/-- If `G' ≤ G`, then any copy of `G` in `H` restricts to a copy of `G'` in `H`. -/
def copyOfLe {W : Type*} {G' G : SimpleGraph V} {H : SimpleGraph W}
    (h : G' ≤ G) (f : Copy G H) : Copy G' H where
  toHom :=
    { toFun := f
      map_rel' := fun hadj => f.toHom.map_rel' (h hadj) }
  injective' := f.injective

/-- If `G' ≤ G`, then `extremalNumber n G' ≤ extremalNumber n G`. -/
lemma extremalNumber_mono_left {G' G : SimpleGraph V} (h : G' ≤ G) (n : ℕ) :
    extremalNumber n G' ≤ extremalNumber n G := by
  have h_cont : G' ⊑ G := ⟨copyOfLe h (Copy.id G)⟩
  exact h_cont.extremalNumber_le

/-- If `s, t : Finset W` satisfy `#s < #t`, then there exists `x ∈ t` with `x ∉ s`. -/
lemma exists_mem_notMem_of_card_lt {W : Type*} [DecidableEq W] {s t : Finset W}
    (h : #s < #t) : ∃ x ∈ t, x ∉ s := by
  have h_sdiff : 0 < #(t \ s) := by
    have h_le := card_sdiff_add_card_inter t s
    have h_inter : #(t ∩ s) ≤ #s := card_le_card inter_subset_right
    omega
  obtain ⟨x, hx⟩ := card_pos.mp h_sdiff
  rw [Finset.mem_sdiff] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- If `G.Adj w₀ u₀` and `G.degree w₀ = 1`, then `u₀` is the unique neighbor of `w₀` in `G`. -/
lemma adj_iff_eq_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {w₀ u₀ v : V} (h_adj : G.Adj w₀ u₀) (h_deg : G.degree w₀ = 1) :
    G.Adj w₀ v ↔ v = u₀ := by
  have h_card : #(G.neighborFinset w₀) = 1 := by
    rw [card_neighborFinset_eq_degree, h_deg]
  obtain ⟨z, hz⟩ := card_eq_one.mp h_card
  have hu₀ : u₀ = z := by
    have h_in : u₀ ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ u₀).mpr h_adj
    rw [hz, mem_singleton] at h_in
    exact h_in
  subst hu₀
  rw [← G.mem_neighborFinset w₀ v, hz, mem_singleton]

/-- Extending a copy of `G.deleteIncidenceSet w₀` in `H_core` to a copy of `G` in `H`
when `G.degree w₀ = 1` and every vertex of `H_core` has degree `0` or `≥ Fintype.card V`. -/
lemma nonempty_copy_of_deleteIncidenceSet_degree_one
    {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w₀ u₀ : V} (h_adj : G.Adj w₀ u₀) (h_deg : G.degree w₀ = 1)
    {H_core H : SimpleGraph W} [DecidableRel H_core.Adj] [DecidableRel H.Adj]
    (h_le : H_core ≤ H)
    (h_core_deg : ∀ x : W, H_core.degree x = 0 ∨ Fintype.card V ≤ H_core.degree x)
    (h_core_pos : 0 < #H_core.edgeFinset)
    (φ : Copy (G.deleteIncidenceSet w₀) H_core) :
    Nonempty (Copy G H) := by
  have hw₀u₀ : w₀ ≠ u₀ := G.ne_of_adj h_adj
  by_cases h_u₀_deg : 0 < H_core.degree (φ u₀)
  · have h_card_le : Fintype.card V ≤ #(H_core.neighborFinset (φ u₀)) := by
      rw [card_neighborFinset_eq_degree]
      rcases h_core_deg (φ u₀) with h0 | hge
      · omega
      · exact hge
    let S₀ : Finset W := (univ.erase w₀).image φ
    have hS₀_lt : #S₀ < #(H_core.neighborFinset (φ u₀)) := by
      have h1 : #S₀ ≤ #(univ.erase w₀) := card_image_le
      have h2 : #(univ.erase w₀) = Fintype.card V - 1 := card_erase_of_mem (mem_univ w₀)
      have h3 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w₀⟩
      omega
    obtain ⟨y, hy_in, hy_not⟩ := exists_mem_notMem_of_card_lt hS₀_lt
    have hy_adj : H.Adj (φ u₀) y := h_le ((H_core.mem_neighborFinset (φ u₀) y).mp hy_in)
    let ψ : V → W := Function.update φ w₀ y
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      by_cases ha : a = w₀ <;> by_cases hb : b = w₀
      · rw [ha, hb]
      · rw [ha] at hab
        simp only [ψ, Function.update_self, Function.update_of_ne hb] at hab
        exfalso
        apply hy_not
        exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩, hab.symm⟩
      · rw [hb] at hab
        simp only [ψ, Function.update_self, Function.update_of_ne ha] at hab
        exfalso
        apply hy_not
        exact mem_image.mpr ⟨a, mem_erase.mpr ⟨ha, mem_univ a⟩, hab⟩
      · simp only [ψ, Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact φ.injective hab
    refine ⟨{ toHom := { toFun := ψ, map_rel' := ?_ }, injective' := hψ_inj }⟩
    intro a b hab
    by_cases ha : a = w₀
    · rw [ha] at hab ⊢
      have hb_eq : b = u₀ := (adj_iff_eq_of_degree_eq_one h_adj h_deg).mp hab
      rw [hb_eq]
      simp only [ψ, Function.update_self, Function.update_of_ne hw₀u₀.symm]
      exact hy_adj.symm
    · by_cases hb : b = w₀
      · rw [hb] at hab ⊢
        have ha_eq : a = u₀ := (adj_iff_eq_of_degree_eq_one h_adj h_deg).mp hab.symm
        rw [ha_eq]
        simp only [ψ, Function.update_self, Function.update_of_ne hw₀u₀.symm]
        exact hy_adj
      · simp only [ψ, Function.update_of_ne ha, Function.update_of_ne hb]
        have h_del_adj : (G.deleteIncidenceSet w₀).Adj a b :=
          deleteIncidenceSet_adj.mpr ⟨hab, ha, hb⟩
        exact h_le (φ.toHom.map_rel' h_del_adj)
  · have h_u₀_zero : H_core.degree (φ u₀) = 0 := by omega
    have h_u₀_no_adj : ∀ v : V, ¬(G.deleteIncidenceSet w₀).Adj u₀ v := by
      intro v hv
      have hadj' : H_core.Adj (φ u₀) (φ v) := φ.toHom.map_rel' hv
      have h_mem : φ v ∈ H_core.neighborFinset (φ u₀) :=
        (H_core.mem_neighborFinset (φ u₀) (φ v)).mpr hadj'
      have h_pos : 0 < H_core.degree (φ u₀) := by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨φ v, h_mem⟩
      omega
    obtain ⟨e, he⟩ := card_pos.mp h_core_pos
    induction e using Sym2.ind with
    | _ z₁ z₂ =>
      have hz_adj : H_core.Adj z₁ z₂ := mem_edgeFinset.mp he
      have hz₁_deg : Fintype.card V ≤ #(H_core.neighborFinset z₁) := by
        rw [card_neighborFinset_eq_degree]
        rcases h_core_deg z₁ with h0 | hge
        · exfalso
          have h_in : z₂ ∈ H_core.neighborFinset z₁ :=
            (H_core.mem_neighborFinset z₁ z₂).mpr hz_adj
          have h_pos : 0 < H_core.degree z₁ := by
            rw [← card_neighborFinset_eq_degree]
            exact card_pos.mpr ⟨z₂, h_in⟩
          omega
        · exact hge
      let U₂ : Finset V := (univ.erase w₀).erase u₀
      have hU₂_card : #U₂ + 2 = Fintype.card V := by
        have h1 : u₀ ∈ univ.erase w₀ := mem_erase.mpr ⟨hw₀u₀.symm, mem_univ u₀⟩
        have h2 : #(univ.erase w₀) = Fintype.card V - 1 := card_erase_of_mem (mem_univ w₀)
        have h3 : #U₂ = #(univ.erase w₀) - 1 := card_erase_of_mem h1
        have h4 : 2 ≤ Fintype.card V := by
          have : #{w₀, u₀} ≤ Fintype.card V := card_le_univ _
          rwa [card_pair hw₀u₀] at this
        omega
      let S₂ : Finset W := U₂.image φ
      have hS₂_le : #S₂ ≤ #U₂ := card_image_le
      have hS₂_lt : #S₂ < #(H_core.neighborFinset z₁) := by omega
      obtain ⟨x, hx_in, hx_not⟩ := exists_mem_notMem_of_card_lt hS₂_lt
      have hx_adj_z₁ : H_core.Adj x z₁ := ((H_core.mem_neighborFinset z₁ x).mp hx_in).symm
      have hx_deg : Fintype.card V ≤ #(H_core.neighborFinset x) := by
        rw [card_neighborFinset_eq_degree]
        rcases h_core_deg x with h0 | hge
        · exfalso
          have h_in : z₁ ∈ H_core.neighborFinset x :=
            (H_core.mem_neighborFinset x z₁).mpr hx_adj_z₁
          have h_pos : 0 < H_core.degree x := by
            rw [← card_neighborFinset_eq_degree]
            exact card_pos.mpr ⟨z₁, h_in⟩
          omega
        · exact hge
      have h_ins_lt : #(insert x S₂) < #(H_core.neighborFinset x) := by
        have : #(insert x S₂) ≤ #S₂ + 1 := card_insert_le x S₂
        omega
      obtain ⟨y, hy_in, hy_not_ins⟩ := exists_mem_notMem_of_card_lt h_ins_lt
      rw [mem_insert, not_or] at hy_not_ins
      rcases hy_not_ins with ⟨hy_ne_x, hy_not⟩
      have hxy_adj : H.Adj x y := h_le ((H_core.mem_neighborFinset x y).mp hy_in)
      let ψ : V → W := Function.update (Function.update φ u₀ x) w₀ y
      have hψ_val : ∀ v : V, v ≠ w₀ → v ≠ u₀ → ψ v = φ v := by
        intro v hvw hvu
        simp [ψ, Function.update_of_ne hvw, Function.update_of_ne hvu]
      have hψ_w₀ : ψ w₀ = y := by simp [ψ]
      have hψ_u₀ : ψ u₀ = x := by simp [ψ, Function.update_of_ne hw₀u₀.symm]
      have hψ_inj : Function.Injective ψ := by
        intro a b hab
        by_cases ha_w : a = w₀
        · rw [ha_w, hψ_w₀] at hab
          by_cases hb_w : b = w₀
          · rw [ha_w, hb_w]
          · by_cases hb_u : b = u₀
            · rw [hb_u, hψ_u₀] at hab; exact absurd hab hy_ne_x
            · rw [hψ_val b hb_w hb_u] at hab
              exfalso; apply hy_not
              exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hb_u, mem_erase.mpr ⟨hb_w, mem_univ b⟩⟩, hab.symm⟩
        · by_cases hb_w : b = w₀
          · rw [hb_w, hψ_w₀] at hab
            by_cases ha_u : a = u₀
            · rw [ha_u, hψ_u₀] at hab; exact absurd hab.symm hy_ne_x
            · rw [hψ_val a ha_w ha_u] at hab
              exfalso; apply hy_not
              exact mem_image.mpr ⟨a, mem_erase.mpr ⟨ha_u, mem_erase.mpr ⟨ha_w, mem_univ a⟩⟩, hab⟩
          · by_cases ha_u : a = u₀
            · rw [ha_u, hψ_u₀] at hab
              by_cases hb_u : b = u₀
              · rw [ha_u, hb_u]
              · rw [hψ_val b hb_w hb_u] at hab
                exfalso; apply hx_not
                exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hb_u, mem_erase.mpr ⟨hb_w, mem_univ b⟩⟩, hab.symm⟩
            · by_cases hb_u : b = u₀
              · rw [hb_u, hψ_u₀, hψ_val a ha_w ha_u] at hab
                exfalso; apply hx_not
                exact mem_image.mpr ⟨a, mem_erase.mpr ⟨ha_u, mem_erase.mpr ⟨ha_w, mem_univ a⟩⟩, hab⟩
              · rw [hψ_val a ha_w ha_u, hψ_val b hb_w hb_u] at hab
                exact φ.injective hab
      refine ⟨{ toHom := { toFun := ψ, map_rel' := ?_ }, injective' := hψ_inj }⟩
      intro a b hab
      by_cases ha_w : a = w₀
      · rw [ha_w] at hab ⊢
        have hb_eq : b = u₀ := (adj_iff_eq_of_degree_eq_one h_adj h_deg).mp hab
        rw [hb_eq, hψ_w₀, hψ_u₀]
        exact hxy_adj.symm
      · by_cases hb_w : b = w₀
        · rw [hb_w] at hab ⊢
          have ha_eq : a = u₀ := (adj_iff_eq_of_degree_eq_one h_adj h_deg).mp hab.symm
          rw [ha_eq, hψ_u₀, hψ_w₀]
          exact hxy_adj
        · have h_del_adj : (G.deleteIncidenceSet w₀).Adj a b :=
            deleteIncidenceSet_adj.mpr ⟨hab, ha_w, hb_w⟩
          have ha_u : a ≠ u₀ := fun h => h_u₀_no_adj b (h ▸ h_del_adj)
          have hb_u : b ≠ u₀ := fun h => h_u₀_no_adj a (h ▸ h_del_adj.symm)
          rw [hψ_val a ha_w ha_u, hψ_val b hb_w hb_u]
          exact h_le (φ.toHom.map_rel' h_del_adj)

/-- Peeling a degree-1 vertex `w₀` changes `extremalNumber n G` by at most `Fintype.card V * n`. -/
lemma extremalNumber_le_deleteIncidenceSet_of_degree_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w₀ u₀ : V} (h_adj : G.Adj w₀ u₀) (h_deg : G.degree w₀ = 1) (n : ℕ) :
    extremalNumber n G ≤ extremalNumber n (G.deleteIncidenceSet w₀) + Fintype.card V * n := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro H _ hH_free
  obtain ⟨H_core, _, h_le, h_core_deg, h_edges⟩ :=
    exists_le_degree_zero_or_ge H (Fintype.card V)
  have h_core_le :
      #H_core.edgeFinset ≤ extremalNumber (Fintype.card (Fin n)) (G.deleteIncidenceSet w₀) := by
    by_cases h_pos : 0 < #H_core.edgeFinset
    · apply card_edgeFinset_le_extremalNumber
      intro ⟨φ⟩
      exact hH_free (nonempty_copy_of_deleteIncidenceSet_degree_one
        h_adj h_deg h_le h_core_deg h_pos φ)
    · omega
  omega

/-- Auxiliary induction for peeling degree-1 vertices of `G` while preserving the vertex type `V`. -/
lemma exists_two_core_reduction_aux :
    ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      #(univ.filter (fun v => 0 < G.degree v)) ≤ k →
      ∃ G_core : SimpleGraph V, ∃ _ : DecidableRel G_core.Adj,
        G_core ≤ G ∧
        (∀ v : V, G_core.degree v = 0 ∨ 2 ≤ G_core.degree v) ∧
        ∀ n : ℕ, extremalNumber n G ≤ extremalNumber n G_core + (Fintype.card V * k) * n
  | 0, G, _, hk => by
    refine ⟨G, inferInstance, le_rfl, ?_, fun n => by simp⟩
    intro v
    left
    have h_empty : univ.filter (fun v => 0 < G.degree v) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    by_contra hv
    have hv_in : v ∈ univ.filter (fun v => 0 < G.degree v) :=
      mem_filter.mpr ⟨mem_univ v, Nat.pos_of_ne_zero hv⟩
    rw [h_empty] at hv_in
    exact notMem_empty v hv_in
  | k + 1, G, _, hk => by
    by_cases h_deg1 : ∃ w₀ : V, G.degree w₀ = 1
    · rcases h_deg1 with ⟨w₀, hw₀⟩
      have hw₀_pos : 0 < G.degree w₀ := by omega
      have h_nb_pos : 0 < #(G.neighborFinset w₀) := by
        rw [card_neighborFinset_eq_degree]
        exact hw₀_pos
      obtain ⟨u₀, hu₀⟩ := card_pos.mp h_nb_pos
      have h_adj : G.Adj w₀ u₀ := (G.mem_neighborFinset w₀ u₀).mp hu₀
      have hk' : #(univ.filter (fun v => 0 < (G.deleteIncidenceSet w₀).degree v)) ≤ k := by
        have h_lt := card_pos_degree_deleteIncidenceSet_lt G hw₀_pos
        omega
      obtain ⟨G_core, hDec, h_le, h_deg, h_ex⟩ :=
        exists_two_core_reduction_aux k (G.deleteIncidenceSet w₀) hk'
      refine ⟨G_core, hDec, h_le.trans (deleteIncidenceSet_le G w₀), h_deg, ?_⟩
      intro n
      have h_step := extremalNumber_le_deleteIncidenceSet_of_degree_one h_adj hw₀ n
      have h_ind := h_ex n
      calc extremalNumber n G
        _ ≤ extremalNumber n (G.deleteIncidenceSet w₀) + Fintype.card V * n := h_step
        _ ≤ (extremalNumber n G_core + (Fintype.card V * k) * n) + Fintype.card V * n := by omega
        _ = extremalNumber n G_core + (Fintype.card V * (k + 1)) * n := by ring
    · refine ⟨G, inferInstance, le_rfl, ?_, fun n => by omega⟩
      intro v
      by_cases hv0 : G.degree v = 0
      · exact Or.inl hv0
      · right
        have hv1 : G.degree v ≠ 1 := fun h1 => h_deg1 ⟨v, h1⟩
        omega

/-- Every finite graph `G : SimpleGraph V` reduces to a 2-core subgraph `G_core ≤ G` on the same
vertex type `V` such that every vertex of `G_core` has degree `0` or `≥ 2`, and `extremalNumber n G`
differs from `extremalNumber n G_core` by at most `(Fintype.card V)^2 * n`. -/
lemma exists_two_core_reduction (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ G_core : SimpleGraph V, ∃ _ : DecidableRel G_core.Adj,
      G_core ≤ G ∧
      (∀ v : V, G_core.degree v = 0 ∨ 2 ≤ G_core.degree v) ∧
      ∀ n : ℕ, extremalNumber n G ≤
        extremalNumber n G_core + (Fintype.card V * Fintype.card V) * n := by
  have hk : #(univ.filter (fun v => 0 < G.degree v)) ≤ Fintype.card V :=
    card_filter_le _ _
  exact exists_two_core_reduction_aux (Fintype.card V) G hk

/-- A graph in which every vertex has degree `0` or `≥ 2` either has `0` edges or at least `2` edges. -/
lemma card_edgeFinset_eq_zero_or_ge_two_of_degree_zero_or_ge_two
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_deg : ∀ v : V, G.degree v = 0 ∨ 2 ≤ G.degree v) :
    #G.edgeFinset = 0 ∨ 2 ≤ #G.edgeFinset := by
  by_cases h_pos : 0 < #G.edgeFinset
  · right
    obtain ⟨e, he⟩ := card_pos.mp h_pos
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := mem_edgeFinset.mp he
      have hu_pos : 0 < G.degree u := by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
      rcases h_deg u with h0 | hge
      · omega
      · exact hge.trans (degree_le_card_edgeFinset G u)
  · left
    omega

/-- If `G` has `0` edges and `Fintype.card V ≤ n`, then `extremalNumber n G = 0`. -/
lemma extremalNumber_eq_zero_of_card_edgeFinset_eq_zero
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_zero : #G.edgeFinset = 0) {n : ℕ} (hn : Fintype.card V ≤ n) :
    extremalNumber n G = 0 := by
  have h_bot : G = ⊥ := edgeFinset_eq_empty.mp (card_eq_zero.mp h_zero)
  subst h_bot
  rw [← Nat.le_zero, ← Fintype.card_fin n, extremalNumber_le_iff]
  intro H _ hH_free
  exfalso
  apply hH_free
  rw [bot_isContained_iff_card_le, Fintype.card_fin]
  exact hn

/-- Bipartiteness is preserved under taking subgraphs `G' ≤ G`. -/
lemma isBipartite_of_le {G' G : SimpleGraph V} (h_le : G' ≤ G) (h_bip : G.IsBipartite) :
    G'.IsBipartite := by
  rcases h_bip with ⟨c⟩
  exact ⟨c.comp (Hom.ofLE h_le)⟩

/-- If `extremalNumber n G` is bounded by `C * n` for all `n ≥ Fintype.card V` and
`extremalNumber n G ~ c * n ^ α` with `α ∈ [1, 2)` and `0 < c`, then `α = 1`. -/
lemma alpha_eq_one_of_extremalNumber_le_linear
    {G : SimpleGraph V} {α c : ℝ} (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (h_equiv : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α))
    {C : ℕ} (h_lin : ∀ n ≥ Fintype.card V, extremalNumber n G ≤ C * n) :
    α = 1 := by
  by_contra h_ne
  have hα_gt : 1 < α := lt_of_le_of_ne hα.1 (Ne.symm h_ne)
  have h_sub_pos : 0 < α - 1 := sub_pos.mpr hα_gt
  obtain ⟨N₀, hN₀⟩ := exists_nat_extremalNumber_sandwich hc h_equiv (by norm_num : (0 : ℝ) < 1 / 2)
  have h_nat : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h_rpow : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop atTop := tendsto_rpow_atTop h_sub_pos
  have h_tendsto : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 1)) atTop atTop :=
    h_rpow.comp h_nat
  have h_ev := h_tendsto.eventually (eventually_gt_atTop ((2 * (C : ℝ) + 1) / c))
  rw [Filter.eventually_atTop] at h_ev
  rcases h_ev with ⟨N₁, hN₁⟩
  have h_ex_n : ∃ n : ℕ, N₀ ≤ n ∧ N₁ ≤ n ∧ Fintype.card V ≤ n ∧ 1 ≤ n :=
    ⟨max (max N₀ N₁) (max (Fintype.card V) 1),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  rcases h_ex_n with ⟨n, hn_N₀, hn_N₁, hn_card, hn1⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h_low := (hN₀ n hn_N₀).1
  have h_up : (extremalNumber n G : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
    exact_mod_cast h_lin n hn_card
  have h_gt := hN₁ n hn_N₁
  have h_rpow_split : (n : ℝ) ^ α = (n : ℝ) ^ (α - 1) * (n : ℝ) := by
    rw [← Real.rpow_add_one hn_pos.ne']
    congr 1
    ring
  have h_ineq : (1 - 1 / 2) * c * (n : ℝ) ^ (α - 1) * (n : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
    calc (1 - 1 / 2) * c * (n : ℝ) ^ (α - 1) * (n : ℝ)
      _ = (1 - 1 / 2) * (c * (n : ℝ) ^ α) := by rw [h_rpow_split]; ring
      _ ≤ (extremalNumber n G : ℝ) := h_low
      _ ≤ (C : ℝ) * (n : ℝ) := h_up
  have h_le : (1 - 1 / 2) * c * (n : ℝ) ^ (α - 1) ≤ (C : ℝ) :=
    le_of_mul_le_mul_right h_ineq hn_pos
  have h_lt : (C : ℝ) < (1 - 1 / 2) * c * (n : ℝ) ^ (α - 1) := by
    have h1 := (div_lt_iff₀ hc).mp h_gt
    linarith
  linarith

/-- If `1 < α`, `0 < c`, `G_core ≤ G`, and `extremalNumber n G ≤ extremalNumber n G_core + C * n`,
then `extremalNumber n G_core` is also asymptotically equivalent to `c * n ^ α`. -/
lemma isEquivalent_of_two_core_reduction
    {G_core G : SimpleGraph V} (h_le : G_core ≤ G)
    {α c : ℝ} (hα : 1 < α) (hc : 0 < c)
    (h_equiv : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α))
    {C : ℕ} (h_add : ∀ n : ℕ, extremalNumber n G ≤ extremalNumber n G_core + C * n) :
    IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G_core : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α) := by
  have h_diff_o :
      (fun n : ℕ => (extremalNumber n G_core : ℝ) - (extremalNumber n G : ℝ)) =o[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ α) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h_sub_pos : 0 < α - 1 := sub_pos.mpr hα
    have h_nat : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    have h_rpow : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop atTop := tendsto_rpow_atTop h_sub_pos
    have h_tendsto : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 1)) atTop atTop :=
      h_rpow.comp h_nat
    have h_ev := h_tendsto.eventually (eventually_gt_atTop ((C : ℝ) / (ε * c)))
    filter_upwards [h_ev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : 0 < (n : ℝ) := by positivity
    have h_mono : (extremalNumber n G_core : ℝ) ≤ (extremalNumber n G : ℝ) := by
      exact_mod_cast extremalNumber_mono_left h_le n
    have h_up : (extremalNumber n G : ℝ) ≤ (extremalNumber n G_core : ℝ) + (C : ℝ) * (n : ℝ) := by
      exact_mod_cast h_add n
    simp only [Real.norm_eq_abs]
    have h_abs : |(extremalNumber n G_core : ℝ) - (extremalNumber n G : ℝ)| ≤ (C : ℝ) * (n : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have h_rpow_split : (n : ℝ) ^ α = (n : ℝ) ^ (α - 1) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn_pos.ne']
      congr 1
      ring
    have h_c_pos : 0 < ε * c := mul_pos hε hc
    have h_C_lt : (C : ℝ) ≤ ε * c * (n : ℝ) ^ (α - 1) := by
      have := (div_lt_iff₀ h_c_pos).mp hn
      linarith
    have h_rhs_nonneg : 0 ≤ c * (n : ℝ) ^ α := by positivity
    rw [abs_of_nonneg h_rhs_nonneg]
    calc |(extremalNumber n G_core : ℝ) - (extremalNumber n G : ℝ)|
      _ ≤ (C : ℝ) * (n : ℝ) := h_abs
      _ ≤ (ε * c * (n : ℝ) ^ (α - 1)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h_C_lt hn_pos.le
      _ = ε * (c * (n : ℝ) ^ α) := by rw [h_rpow_split]; ring
  have h_G_o :
      (fun n : ℕ => (extremalNumber n G : ℝ) - c * (n : ℝ) ^ α) =o[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ α) := h_equiv
  have h_sum := h_diff_o.add h_G_o
  have h_fn_eq :
      ((fun n : ℕ => (extremalNumber n G_core : ℝ)) - (fun n : ℕ => c * (n : ℝ) ^ α)) =
      (fun x : ℕ => (extremalNumber x G_core : ℝ) - (extremalNumber x G : ℝ) +
        ((extremalNumber x G : ℝ) - c * (x : ℝ) ^ α)) := by
    ext n
    simp only [Pi.sub_apply]
    ring
  rw [Asymptotics.IsEquivalent, h_fn_eq]
  exact h_sum

/-- Complete 2-Core Peeling Dichotomy: for any bipartite graph `G : SimpleGraph V` with
`extremalNumber n G ~ c * n ^ α` (`α ∈ [1, 2)`, `0 < c`), either `α ∈ Set.range ((↑) : ℚ → ℝ)`
(when `α = 1`, including when the 2-core of `G` is empty, i.e., `G` is a forest), or `1 < α < 2`
and `G` contains a bipartite 2-core subgraph `G_core ≤ G` with `2 ≤ #G_core.edgeFinset`,
`∀ v : V, G_core.degree v = 0 ∨ 2 ≤ G_core.degree v`, and `extremalNumber n G_core ~ c * n ^ α`. -/
lemma two_core_dichotomy_of_isEquivalent
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {α c : ℝ} (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (h_equiv : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    α ∈ Set.range ((↑) : ℚ → ℝ) ∨
      (1 < α ∧ α < 2 ∧ ∃ G_core : SimpleGraph V, ∃ _ : DecidableRel G_core.Adj,
        G_core ≤ G ∧
        G_core.IsBipartite ∧
        2 ≤ #G_core.edgeFinset ∧
        (∀ v : V, G_core.degree v = 0 ∨ 2 ≤ G_core.degree v) ∧
        IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G_core : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)) := by
  by_cases hα1 : α = 1
  · exact Or.inl (alpha_eq_one_mem_range_rat hα1)
  · have hα_gt : 1 < α := lt_of_le_of_ne hα.1 (Ne.symm hα1)
    rcases exists_two_core_reduction G with ⟨G_core, hDec, h_le, h_deg, h_add⟩
    rcases card_edgeFinset_eq_zero_or_ge_two_of_degree_zero_or_ge_two h_deg with h_zero | h_ge_two
    · left
      have h_lin : ∀ n ≥ Fintype.card V,
          extremalNumber n G ≤ (Fintype.card V * Fintype.card V) * n := by
        intro n hn
        have h0 := extremalNumber_eq_zero_of_card_edgeFinset_eq_zero h_zero hn
        have h_b := h_add n
        omega
      exact alpha_eq_one_mem_range_rat
        (alpha_eq_one_of_extremalNumber_le_linear hα hc h_equiv h_lin)
    · right
      exact ⟨hα_gt, hα.2, G_core, hDec, h_le, isBipartite_of_le h_le h_bip, h_ge_two, h_deg,
        isEquivalent_of_two_core_reduction h_le hα_gt hc h_equiv h_add⟩

end Erdos713
