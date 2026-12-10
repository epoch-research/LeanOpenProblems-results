import FormalConjecturesUtil

/-! # Local projective atlas for excluding mixed residue-hyperplane incidences

In a local integral frame, let `G` be the nonzero residual matrix of a normalized
transition to another lattice frame. Outside `ker G`, membership of a target
residue hyperplane is read by applying its row form to `G x`. Thus either all
IN or all OUT labels in this local chart lie in a proper linear subspace. This
remains true for singular `G`, where no such membership test is assumed on
`ker G`. In a local chart of low hyperplane occupancy this bounds mixed edges
by pair-injectivity. The tile estimate counts all mixed edges once, allowing
exceptional roots with no atlas certificate. -/

namespace Erdos101.LocalAtlas

open Finset
open scoped Classical

variable {k j : Type*} [Field k] [Field j]
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable {D : Type*} [AddCommGroup D] [Module j D]
variable {X E C : Type*}

theorem mask_dichotomy (T : Finset X) (v : X → V) (keep : X → Prop)
    (G : V →ₗ[k] W) (h : W →ₗ[k] k) (hG : G ≠ 0)
    (hkeep : ∀ x ∈ T, G (v x) ≠ 0 → (keep x ↔ h (G (v x)) = 0)) :
    ∃ S : Submodule k V, S ≠ ⊤ ∧
      ((∀ x ∈ T, keep x → v x ∈ S) ∨ (∀ x ∈ T, ¬ keep x → v x ∈ S)) := by
  classical
  by_cases hx : h.comp G = 0
  · refine ⟨G.ker, mt LinearMap.ker_eq_top.mp hG, Or.inr ?_⟩
    intro x hxt hno
    rw [LinearMap.mem_ker]
    by_contra hn
    apply hno; apply (hkeep _ hxt hn).2
    exact LinearMap.congr_fun hx (v x)
  · refine ⟨(h.comp G).ker, mt LinearMap.ker_eq_top.mp hx, Or.inl ?_⟩
    intro x hxt hyes
    change h (G (v x)) = 0
    by_cases hg : G (v x) = 0
    · simp [hg]
    · exact (hkeep x hxt hg).1 hyes

theorem occupancy_of_spanning (T : Finset X) (actual : X → D) (v : X → V) (A : ℕ)
    (hactual : ∀ G : Submodule j D, G ≠ ⊤ →
      (T.filter (fun x ↦ actual x ∈ G)).card ≤ A)
    (hspan : ∀ t ⊆ T, Submodule.span j (actual '' (t : Set X)) = ⊤ →
      Submodule.span k (v '' (t : Set X)) = ⊤) :
    ∀ S : Submodule k V, S ≠ ⊤ → (T.filter (fun x ↦ v x ∈ S)).card ≤ A := by
  classical
  intro S hS
  let t := T.filter fun x ↦ v x ∈ S
  let G := Submodule.span j (actual '' (t : Set X))
  have hg : G ≠ ⊤ := by
    intro h
    have hh := hspan t (filter_subset _ _) h
    apply hS
    apply top_unique
    rw [← hh]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_filter.mp hx).2
  apply le_trans _ (hactual G hg)
  apply card_le_card; intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, Submodule.subset_span ⟨x,hx,rfl⟩⟩

structure Certificate (k V W : Type*) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (keep : X → Prop) (A U : ℕ) where
  host : Finset X
  v : X → V
  G : V →ₗ[k] W
  h : W →ₗ[k] k
  nonzero : G ≠ 0
  mask : ∀ x ∈ host, G (v x) ≠ 0 → (keep x ↔ h (G (v x)) = 0)
  occupy : ∀ S : Submodule k V, S ≠ ⊤ → (host.filter (fun x ↦ v x ∈ S)).card ≤ A
  small : host.card ≤ U

theorem tile_bound {keep : X → Prop} {A U : ℕ} (ct : Certificate k V W keep A U)
    (F : Finset E) (inside outside : E → X)
    (hs : ∀ e ∈ F, inside e ∈ ct.host ∧ outside e ∈ ct.host)
    (hm : ∀ e ∈ F, keep (inside e) ∧ ¬keep (outside e))
    (hp : Set.InjOn (fun e ↦ (inside e, outside e)) (F : Set E)) :
    F.card ≤ A * U := by
  classical
  let I := ct.host.filter keep
  let O := ct.host.filter (fun x ↦ ¬keep x)
  have hprod : F.card ≤ I.card * O.card := by
    rw [←card_product]
    apply card_le_card_of_injOn _ _ hp
    intro e he
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(hs e he).1,(hm e he).1⟩,
      mem_filter.mpr ⟨(hs e he).2,(hm e he).2⟩⟩
  obtain ⟨S,hS,hI|hO⟩ := mask_dichotomy ct.host ct.v keep ct.G ct.h ct.nonzero ct.mask
  · have hi : I.card ≤ A := le_trans (card_le_card (t := ct.host.filter (fun x ↦ ct.v x ∈ S))
        (fun _ hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1, hI _ (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩))
        (ct.occupy S hS)
    exact hprod.trans (Nat.mul_le_mul hi ((card_filter_le _ _).trans ct.small))
  · have ho : O.card ≤ A := le_trans (card_le_card (t := ct.host.filter (fun x ↦ ct.v x ∈ S))
        (fun _ hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1, hO _ (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩))
        (ct.occupy S hS)
    rw [mul_comm A U]
    exact hprod.trans (Nat.mul_le_mul ((card_filter_le _ _).trans ct.small) ho)

theorem atlas_bound {keep : X → Prop} {A U : ℕ} (F bad : Finset E) (tiles : Finset C)
    (tile : E → C) (inside outside : E → X)
    (cover : ∀ e ∈ F, tile e ∈ tiles) (hm : ∀ e ∈ F, keep (inside e) ∧ ¬keep (outside e))
    (hp : Set.InjOn (fun e ↦ (inside e,outside e)) (F : Set E))
    (cert : ∀ e ∈ F, e ∉ bad → ∃ ct : Certificate k V W keep A U,
      ∀ x ∈ F, tile x = tile e → inside x ∈ ct.host ∧ outside x ∈ ct.host) :
    F.card ≤ bad.card + tiles.card * (A * U) := by
  classical
  let D := F \ bad
  have hd : D ⊆ F := sdiff_subset
  have hsum : D.card ≤ tiles.card * (A * U) := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo tile (D : Set E) (tiles : Set C) from
      fun x hx ↦ cover x (hd hx))]
    calc
      _ ≤ ∑ _ ∈ tiles, A*U := by
        apply sum_le_sum; intro c _
        let D' := D.filter (fun x ↦ tile x = c)
        by_cases hv : D'.Nonempty
        · obtain ⟨e,he⟩ := hv
          obtain ⟨hde,hce⟩ := mem_filter.mp he
          obtain ⟨ct,hct⟩ := cert e (hd hde) (mem_sdiff.mp hde).2
          have hSub : D' ⊆ F := (filter_subset _ _).trans hd
          exact tile_bound ct D' inside outside
            (fun x hx ↦ hct x (hSub hx) ((mem_filter.mp hx).2.trans hce.symm))
            (fun x hx ↦ hm x (hSub hx)) (hp.mono hSub)
        · change D'.card ≤ _
          simp [Finset.not_nonempty_iff_eq_empty.mp hv]
      _ = _ := by simp
  have hn := card_sdiff_add_card_inter F bad
  have hb := card_le_card (inter_subset_right (s₁ := F) (s₂ := bad))
  change (F \ bad).card ≤ _ at hsum
  omega

end Erdos101.LocalAtlas
