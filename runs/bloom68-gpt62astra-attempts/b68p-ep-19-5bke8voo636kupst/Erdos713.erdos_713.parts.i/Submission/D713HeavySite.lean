import Submission.D713HeavyArms
import Submission.D713HeavyDense

/-! Heavy branch of the packed-book extraction. No filler or marked page
is required. At each internal switch the second witness is the selected
`V₁`; the terminal uses only the `A` entry of its pair. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack
open SimpleGraph Finset Function Filter D713.Route
open scoped Classical
noncomputable section
namespace Heavy
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Deck G} {θ : ℝ}

omit [Fintype V] in
private theorem different {i j x y} (ne : i ≠ j) (h : HasRole D i x) (h' : HasRole D j y) : x ≠ y :=
  fun e ↦ ne (role_unique D (e ▸ h) h')

/-- Open the switch at each internal odd coordinate. All states have the
other spine role; among root and partner positions a token determines its owner. -/
def site (S : Selection D θ) (F : Wire.Arms S.graph S.shore len) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (large : 1 ≤ θ * (Fintype.card V:ℝ)^(1/256:ℝ)) : Site D false θ := by
  let d (j : Gadget.Link len) := S.partner (F.root (.inr j))
  have dr (j) : HasRole D V₁ (d j) := S.vRole (F.inside _)
  have ar (r) := S.aRole (F.inside r)
  have br (s) : HasRole D B (F.state s) := by
    obtain ⟨a,ha,h⟩ := F.incident s; exact (S.witnesses ha h).1
  have owner {r s : Gadget.BookID len} {z : V} (h : z ∈ S.token (F.root r)) (h' : z ∈ S.token (F.root s)) : r = s := by
    by_contra ne
    exact Finset.disjoint_left.mp (S.tokenSep (F.inside r) (F.inside s) (F.root.injective.ne ne)) h h'
  have dinj : Injective d := by
    intro j k e; apply Sum.inr.inj (α := Fin 8)
    exact owner (S.tokenV (F.root (.inr j))) (show d j ∈ S.token (F.root (.inr k)) by rw [e]; exact S.tokenV _)
  let v : Bare → V := Sum.elim F.state (Sum.elim F.root d)
  have inj : Injective v := by
    refine Sum.elim_injective.mpr ⟨F.state.injective,Sum.elim_injective.mpr ⟨F.root.injective,dinj,?_⟩,?_⟩
    · exact fun r j ↦ different (by decide : A ≠ V₁) (ar r) (dr j)
    · rintro s (r|j)
      · exact different (by decide : B ≠ A) (br s) (ar r)
      · exact different (by decide : B ≠ V₁) (br s) (dr j)
  refine ⟨⟨v,inj⟩,?_,?_,?_,?_,?_,?_⟩
  · intro j g hg; have before := (S.witnesses (F.inside _) (F.before j)).2
    have after_ := (S.witnesses (F.inside _) (F.afterEdge j)).2
    rcases mem_insert.mp hg with rfl|h
    · exact ⟨before.1,after_.1⟩
    · obtain rfl := mem_singleton.mp h; exact ⟨before.2,after_.2⟩
  · intro f; exact (S.witnesses (F.inside _) (F.thin f)).2.1
  · intro r; exact S.fiberLive (F.inside r)
  · intro r s ne
    exact (S.tokenSep (F.inside r) (F.inside s) (F.root.injective.ne ne)).mono (S.tokenR (F.inside r)) (S.tokenR (F.inside s))
  · rintro r (s|t|j) hit
    · exact (S.bOff (F.inside r) (br s) hθ.1 large hit).elim
    · obtain rfl : r = t := owner (S.tokenR (F.inside r) hit) (S.tokenA (F.inside t)); exact Or.inl rfl
    · exact Or.inr ⟨j,owner (S.tokenR (F.inside r) hit) (S.tokenV (F.root (.inr j))),rfl⟩
  · intro j f hf
    exact different (by decide : B ≠ V₁) ⟨f,(mem_filter.mp hf).1,rfl⟩ (dr j)
end Heavy

/-- A regular deck supported at least half on heavy opposite pairs admits the
required bare site (oriented with the left spine role as root). -/
theorem heavySite (c C θ : ℝ) (hc : 0<c) (hC : 0<C) (hθ : 0<θ) (hθ' : θ<1) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (D : Deck G), D.Regular c C →
      D.books.card ≤ 2*D.heavy.card → HasSite D θ := by
  have lim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/256)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Heavy.dense c C θ hc hC hθ, lim.eventually_ge_atTop (1/θ),
    routing_eventually 0 7 8 (Heavy.Wire.run len) (by decide) (by decide)] with n dense big route
  intro G D reg many
  obtain ⟨S,edges⟩ := dense G D reg many
  let l : Labels (Fin n) Empty := fun _ ↦ ∅
  have H : Local (G := S.graph) l univ 0 := ⟨fun _ _ _ _ ↦ le_rfl,fun _ _ z ↦ z.elim⟩
  obtain ⟨net⟩ := route S.graph l S.shore (Fintype.card_fin n).le edges S.cross H
  refine ⟨false,⟨Heavy.site S (Heavy.Wire.arms net S.cross) ⟨hθ,hθ'⟩ ?_⟩⟩
  rw [Fintype.card_fin,mul_comm]; exact (div_le_iff₀ hθ).mp big

end
end D713.Pack
