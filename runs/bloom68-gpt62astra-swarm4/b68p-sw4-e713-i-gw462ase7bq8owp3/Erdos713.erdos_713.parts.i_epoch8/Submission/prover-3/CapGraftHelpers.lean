import Submission.CapGraftLists
import Submission.CapGraftGreedy
import Submission.CapGraftHelperIndex

/-! Two-helper grafts. Parity selects a different helper for the two ties at any
even source. All helpers and all screened columns are reserved before the even-side
columns are filled. -/
namespace Cap713.Sample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {G : Graph n} {R : Fin n → Fin n → Prop} {τ : ℝ} {assist : Fin n → Finset (Fin n)}

/-- Pairwise distinct helpers for all ties; the two ports of a source go to different ties. -/
lemma Screen.helper_assignment (cfg : Screen G R τ assist)
    (h : ∀ i : Ev, 2 ≤ (assist (cfg.pos i.val)).card) :
    ∃ r : Tie ↪ Fin n, ∀ e, r e ∈ assist (cfg.pos (tieKey e).1.val) := by
  let pick (i : Ev) := takeMembers (assist (cfg.pos i.val)) 2 (h i)
  let port (e : Tie) : Fin 2 := if evenPos (lo e) then 0 else 1
  let r (e : Tie) : Fin n := (pick (tieKey e).1 (port e)).val
  have hit (e) : r e ∈ assist (cfg.pos (tieKey e).1.val) := (pick _ _).property
  refine ⟨⟨r,?_⟩,hit⟩
  intro e f he
  by_cases hs : (tieKey e).1 = (tieKey f).1
  · have hport : port e = port f := by
      change (pick (tieKey e).1 (port e)).val = (pick (tieKey f).1 (port f)).val at he
      rw [hs] at he; exact (pick _).injective (Subtype.ext he)
    apply tie_source_unique _ hs
    by_cases a : evenPos (lo e) <;> by_cases b : evenPos (lo f)
    · exact iff_of_true a b
    · unfold port at hport; rw [if_pos a,if_neg b] at hport; contradiction
    · unfold port at hport; rw [if_neg a,if_pos b] at hport; contradiction
    · exact iff_of_false a b
  · exact (Finset.disjoint_left.mp (cfg.helper_sep _ _ hs) (hit e) (he ▸ hit f)).elim

/-- Use two columns seen by `r` as full and odd-side; select all pure columns from
the complement of these two *in the pool*. -/
lemma choose_seen_pool (S : Finset (Fin n)) (r : Fin n) (hc : t+1 ≤ S.card)
    (hsee : 2 ≤ (S.filter (G.Adj r)).card) :
    ∃ c : PoolIdx ↪ S, ∀ j : Fin 2, G.Adj r (c (.inr j)).val := by
  classical
  let two := takeMembers (S.filter (G.Adj r)) 2 hsee
  let seen : Fin 2 ↪ S := ⟨fun j => ⟨(two j).val,(mem_filter.mp (two j).property).1⟩,
    fun _ _ he => two.injective (Subtype.ext (congrArg (fun x : S => x.val) he))⟩
  let used := univ.image (fun j => (seen j).val)
  have hu : used.card ≤ 2 := card_image_le.trans (by simp)
  have hc' := card_le_card_sdiff_add_card (s:=S) (t:=used)
  let fill := takeMembers (S \ used) (t-1) (by omega)
  let pure : Fin (t-1) ↪ S := ⟨fun i => ⟨(fill i).val,(mem_sdiff.mp (fill i).property).1⟩,
    fun _ _ he => fill.injective (Subtype.ext (congrArg (fun x : S => x.val) he))⟩
  let c := joinLabels pure seen (fun i j he => (mem_sdiff.mp (fill i).property).2
    (show (pure i).val ∈ used from (congrArg Subtype.val he) ▸ mem_image_of_mem _ (mem_univ j)))
  exact ⟨c,fun j => (mem_filter.mp (two j).property).2⟩

/-- Helper graft with the choices already restricted to the designated oriented ties.
It is enough to have *at least* `t+1` pool columns. -/
theorem nonempty_copy_of_assigned_helpers (cfg : Screen G R τ assist) (bch : Bunches G cfg.pos)
    (r : Tie ↪ Fin n) (hr : ∀ e, r e ∈ assist (cfg.pos (tieKey e).1.val))
    (hc : ∀ e, t+1 ≤ (crossPool (G:=G) cfg.pos (.inr e)).card)
    (hsee : ∀ e, 2 ≤ ((crossPool (G:=G) cfg.pos (.inr e)).filter (G.Adj (r e))).card)
    (hlarge : ∀ e, graftSize ≤ (pool G (cfg.pos (tieKey e).1.val) (r e)).card) : Nonempty (H.Copy G) := by
  classical
  choose c cs using fun e => choose_seen_pool _ (r e) (hc e) (hsee e)
  let frameLab : ∀ b : Piece, FrameSlot b ↪ Fin n
    | .points => cfg.pos
    | .stars => cfg.star
    | .cross (.inl z) => (bch z).trans (Function.Embedding.subtype _)
    | .cross (.inr e) => (c e).trans (Function.Embedding.subtype _)
  have hit (b) (j : FrameSlot b) : frameLab b j ∈ cfg.privateList b := by
    rcases b with _|_|(z|e)
    · exact cfg.point_private _
    · exact cfg.star_private _
    · exact cfg.pool_private (bch z j).property
    · exact cfg.pool_private (c e j).property
  let frame := packLabels frameLab cfg.privateList cfg.private_sep hit
  have sep (p : Frame) (e : Tie) : frame p ≠ r e := by
    obtain ⟨b,i⟩ := p; rcases b with _|_|(z|f)
    · exact fun he => cfg.helper_pts _ _ (he ▸ hr e)
    · exact fun he => cfg.helper_star _ _ (he ▸ hr e)
    · exact fun he => cfg.helper_not_pool (hr e) (.inl z) (he ▸ (bch z i).property)
    · exact fun he => cfg.helper_not_pool (hr e) (.inr f) (he ▸ (c f i).property)
  let base := joinLabels frame r sep
  let _inst : Nonempty (Fin n) := ⟨cfg.star 0⟩
  obtain ⟨f,hbase,hfresh⟩ := extend_with_fresh base (fun e => pool G (cfg.pos (tieKey e).1.val) (r e))
    (fun e => card_helperPlaces.le.trans (hlarge e))
  let total := helperLayout.toEmbedding.trans f
  let lab (e : Tie) : LocalIdx ↪ Fin n := (Function.Embedding.sigmaMk (.cross (.inr e))).trans total
  have root (p : Pos) : total ⟨.points,p⟩ = cfg.pos p := hbase (.inl ⟨.points,p⟩)
  have pure (e) (i : Fin (t-1)) : lab e (.inl i) = (c e (.inl i)).val := hbase (.inl ⟨.cross (.inr e),.inl i⟩)
  have full (e) : lab e (.inr 0) = (c e (.inr 0)).val := hbase (.inl ⟨.cross (.inr e),.inr 0⟩)
  have odd (e) : lab e (.inr 2) = (c e (.inr 1)).val := hbase (.inl ⟨.cross (.inr e),.inr 1⟩)
  have aux (e) : lab e (.inr 3) = r e := hbase (.inr e)
  have fresh (e) (i : LocalIdx) (p : Pos) : lab e i ≠ cfg.pos p := by
    intro he
    have eq := total.injective (show total ⟨.cross (.inr e),i⟩ = total ⟨.points,p⟩ from he.trans (root p).symm)
    exact Piece.noConfusion (congrArg Sigma.fst eq)
  let w : TieLocals G cfg.pos := fun e => {
    label := lab e
    pureP i := pure e i ▸ (mem_pool_iff.mp (c e (.inl i)).property).1
    pureQ i := pure e i ▸ (mem_pool_iff.mp (c e (.inl i)).property).2
    fullP := full e ▸ (mem_pool_iff.mp (c e (.inr 0)).property).1
    fullQ := full e ▸ (mem_pool_iff.mp (c e (.inr 0)).property).2
    leftP := (mem_pool_iff.mp (hfresh e)).1
    rightQ := odd e ▸ (mem_pool_iff.mp (c e (.inr 1)).property).2
    auxF := by rw [aux,full]; exact cs e 0
    auxL := by rw [aux]; exact (mem_pool_iff.mp (hfresh e)).2
    auxR := by rw [aux,odd]; exact cs e 1
    freshP i := fresh e i _
    freshQ i := fresh e i _ }
  refine ⟨copyOfGraft cfg.pos cfg.star cfg.star_adj bch w ?_⟩
  have he (p : Place) : total p = graftMap cfg.pos cfg.star bch w p := by
    obtain ⟨b,i⟩ := p; rcases b with _|_|(z|e)
    · exact root _
    · exact hbase (.inl ⟨.stars,i⟩)
    · exact hbase (.inl ⟨.cross (.inl z),i⟩)
    · rfl
  rw [← funext he]; exact total.injective

/-- It suffices that the helper sets contain two options on the related sources.
This form permits helper prescriptions only on active sources, not all host vertices. -/
theorem nonempty_copy_of_two_helpers (cfg : Screen G R τ assist) (γ : ℝ)
    (hn : (graftSize : ℝ) ≤ γ*Real.sqrt n)
    (hR : ∀ x y, R x y → t+1 ≤ code G x y ∧ 2 ≤ (assist x).card ∧
      ∀ u ∈ assist x, γ*Real.sqrt n ≤ code G x u ∧ 2 ≤ ((pool G x y).filter (G.Adj u)).card) :
    Nonempty (H.Copy G) := by
  let j : Od := ⟨(0,1),by decide⟩
  obtain ⟨r,hr⟩ := cfg.helper_assignment (fun i => (hR _ _ (cfg.allRel i j)).2.1)
  let bch := cfg.bunches (fun x y h => (Nat.le_succ _).trans (hR x y h).1)
  have h (e : Tie) := hR _ _ (cfg.crossRel (.inr e))
  refine nonempty_copy_of_assigned_helpers cfg bch r hr (fun e => (h e).1.trans (pool_ge_code ..))
    (fun e => ((h e).2.2 _ (hr e)).2) ?_
  intro e; apply le_trans _ (pool_ge_code ..); exact_mod_cast hn.trans ((h e).2.2 _ (hr e)).1

/-- Actual ordinary copy for the given two distinct prescribed helpers. The screen
already guarantees that helpers at a sampled source are not any of the sampled points. -/
def copyOfTwoHelpers (cfg : Screen G R τ assist) (u₁ u₂ : Fin n → Fin n) (γ : ℝ)
    (hn : (graftSize : ℝ) ≤ γ*Real.sqrt n) (ha : ∀ x, assist x = {u₁ x, u₂ x})
    (hd : ∀ x, u₁ x ≠ u₂ x)
    (hc : ∀ x u, u ∈ assist x → γ*Real.sqrt n ≤ code G x u)
    (hR : ∀ x y, R x y → code G x y = t+1 ∧ ∀ u ∈ assist x, 2 ≤ ((pool G x y).filter (G.Adj u)).card) :
    H.Copy G := Classical.choice (nonempty_copy_of_two_helpers cfg γ hn (by
      intro x y h; refine ⟨(hR x y h).1.ge,?_,fun u hu => ⟨hc x u hu,(hR x y h).2 u hu⟩⟩
      rw [ha,card_pair (hd x)]))

end
end Cap713.Sample
