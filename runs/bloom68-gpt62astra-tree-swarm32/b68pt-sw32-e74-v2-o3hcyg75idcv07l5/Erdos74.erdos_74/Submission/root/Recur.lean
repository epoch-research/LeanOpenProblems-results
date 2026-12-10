import Submission.Annulus

/-!
# Recursive patching of bipartite colorings

An exceptional set of at most `2*k` vertices can be absorbed into a
four-coloring. Away from its radius-`rad k` neighborhood the coloring uses
just the first two colors. This last property allows us to swap the two
palettes when gluing the coloring inside a cut to a bipartite coloring outside.
-/

open SimpleGraph
namespace E74

private theorem repair_endpoints {V : Type*} [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    {k : ℕ} (h : Repair G W k) :
    ∃ T : Finset V, T.card ≤ 2*k ∧ ∃ c : V → Bool, ProperOn G (W \ T) c := by
  classical
  obtain ⟨E, hE, c, hc⟩ := h
  refine ⟨E.biUnion Sym2.toFinset, ?_, c, ?_⟩
  · have bound := Finset.card_biUnion_le_card_mul E Sym2.toFinset 2 (fun i _ => by
      rw [Sym2.card_toFinset]; split <;> decide)
    omega
  · intro x y hx hy hxy
    apply hc (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
    intro he
    apply (Finset.mem_sdiff.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨s(x,y), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩

private theorem patch_glue {V : Type*} [DecidableEq V] {G : SimpleGraph V} {W U I : Finset V}
    {c0 : V → Bool} {c1 : V → Bool × Bool} (h0 : ProperOn G (W \ U) c0)
    (h1 : ProperOn G (W ∩ U) c1)
    (hdef : ∀ y ∈ W ∩ U, y ∉ I → (c1 y).1 = false)
    (hsep : ∀ ⦃x y : V⦄, x ∈ I → G.Adj x y → y ∈ U) :
    ∃ c : V → Bool × Bool, ProperOn G W c ∧ ∀ x, x ∉ U → (c x).1 = false := by
  let flip : Bool × Bool → Bool × Bool := fun p ↦ (!p.1, p.2)
  have hf (p : Bool × Bool) : flip (flip p) = p := by simp [flip]
  let c := fun x ↦ if x ∈ U then flip (c1 x) else (false, c0 x)
  refine ⟨c, ?_, fun x hx ↦ by simp [c, hx]⟩
  intro x y hxW hyW ha
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simpa only [c, if_pos hx, if_pos hy] using fun heq ↦
      h1 (Finset.mem_inter.mpr ⟨hxW,hx⟩) (Finset.mem_inter.mpr ⟨hyW,hy⟩) ha
        (by simpa only [hf] using congrArg flip heq)
  · have hxI : x ∉ I := fun h ↦ hy (hsep h ha)
    simp [c, hx, hy, flip, hdef x (Finset.mem_inter.mpr ⟨hxW,hx⟩) hxI]
  · have hyI : y ∉ I := fun h ↦ hx (hsep h ha.symm)
    simp [c, hx, hy, flip, hdef y (Finset.mem_inter.mpr ⟨hyW,hy⟩) hyI]
  · intro heq
    apply h0 (Finset.mem_sdiff.mpr ⟨hxW,hx⟩) (Finset.mem_sdiff.mpr ⟨hyW,hy⟩) ha
    simpa [c,hx,hy] using congrArg Prod.snd heq

private theorem colorable_four_of_proper {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : V → Bool × Bool} (hc : ProperOn G Finset.univ c) : G.Colorable 4 := by
  let e : Bool × Bool ≃ Fin 4 := Fintype.equivOfCardEq (by decide)
  exact ⟨Coloring.mk (fun x => e (c x)) (fun {x y} hxy =>
    e.injective.ne (hc (Finset.mem_univ _) (Finset.mem_univ _) hxy))⟩

theorem colorable_of_local {V : Type*} [Fintype V] (G : SimpleGraph V)
    (loc : ∀ (k : ℕ) (S : Finset V), S.card ≤ 2*(k+1) → Repair G (ball G S (rad (k+1))) k) :
    G.Colorable 4 := by
  classical
  have main (k : ℕ) : ∀ (S W : Finset V), S.card ≤ 2*k → ∀ c0 : V → Bool,
      ProperOn G (W \ S) c0 → ∃ c : V → Bool × Bool,
        ProperOn G W c ∧ ∀ x, x ∉ ball G S (rad k) → (c x).1 = false := by
    induction k with
    | zero =>
      intro S W hs c0 h0
      have hs' : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst S
      have hw : ProperOn G W c0 := by simpa only [Finset.sdiff_empty] using h0
      refine ⟨fun x => (false, c0 x), ?_, by simp⟩
      intro x y hx hy hxy heq
      exact hw hx hy hxy (congrArg Prod.snd heq)
    | succ k ih =>
      intro S W hs c0 h0
      obtain ⟨T, hT, c', hTcol⟩ := repair_endpoints (loc k S hs)
      obtain ⟨U, hSU, hUB, hsep⟩ := annulus G S T k hT
      have hsub : ProperOn G ((W ∩ U) \ (T ∩ U)) c' := by
        have inc : (W ∩ U) \ (T ∩ U) ⊆ ball G S (rad (k+1)) \ T := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hx, hn⟩
          have hu := (Finset.mem_inter.mp hx).2
          exact Finset.mem_sdiff.mpr ⟨hUB hu, fun ht => hn (Finset.mem_inter.mpr ⟨ht, hu⟩)⟩
        exact fun _ _ hx hy hxy => hTcol (inc hx) (inc hy) hxy
      have htu : (T ∩ U).card ≤ 2*k := (Finset.card_le_card Finset.inter_subset_left).trans hT
      obtain ⟨c1, h1, hd⟩ := ih (T ∩ U) (W ∩ U) htu c' hsub
      have h0' : ProperOn G (W \ U) c0 := by
        have inc : W \ U ⊆ W \ S := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hw, hn⟩
          exact Finset.mem_sdiff.mpr ⟨hw, fun h => hn (hSU h)⟩
        exact fun _ _ hx hy hxy => h0 (inc hx) (inc hy) hxy
      have hnb : ∀ ⦃x y⦄, x ∈ ball G (T ∩ U) (rad k) → G.Adj x y → y ∈ U :=
        fun _ _ hx hxy => hsep (mem_ball_succ_of_adj hx hxy)
      obtain ⟨c, hc, hd'⟩ := patch_glue h0' h1 (fun x _ h => hd x h) hnb
      exact ⟨c, hc, fun x hx => hd' x (fun hu => hx (hUB hu))⟩
  let W := (Finset.univ : Finset V)
  have hempty : ProperOn G (W \ W) (fun _ => false) := by simp [ProperOn]
  obtain ⟨c, hc, _⟩ := main W.card W W (by omega) _ hempty
  exact colorable_four_of_proper hc

end E74
