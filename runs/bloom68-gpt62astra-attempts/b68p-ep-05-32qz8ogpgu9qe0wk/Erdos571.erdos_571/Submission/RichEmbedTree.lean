import Submission.RichEmbedPack

/-! Embed the star and its private branches in the minimum-degree pair of shores. -/
namespace Ex571.RichEmbed
open Finset

variable {V : Type} {G : SimpleGraph V}

/-- `q` lists the new vertices, including the leaf but not the starting vertex.
For a branch of length zero the leaf is the starting vertex. -/
def Reaches (G : SimpleGraph V) : V → List V → V → Prop
  | u, [], y => u = y
  | u, v :: q, y => G.Adj u v ∧ Reaches G v q y

theorem Reaches.attach {u y : V} {q l : List V} (b : Reaches G u q y)
    (h : (y :: l).IsChain G.Adj) : (u :: (q ++ l)).IsChain G.Adj := by
  induction q generalizing u with
  | nil => change u = y at b; simpa [b] using h
  | cons v q ih => exact List.isChain_cons_cons.mpr ⟨b.1, ih b.2⟩

/-- The shore at a given remaining distance from the desired leaf shore. -/
private def shore (Y Z : Finset V) (n : ℕ) : Finset V := if n % 2 = 0 then Y else Z

/-- Grow a branch, charging one fresh vertex and switching shores at each step. -/
private theorem grow [DecidableEq V] [DecidableRel G.Adj] {S : ℕ} {side : ℕ → Finset V}
    (step : ∀ n u, u ∈ side (n+1) → S ≤ ((side n).filter (G.Adj u)).card)
    (r : ℕ) (F : Finset V) (space : F.card + r ≤ S) (u : V) (hu : u ∈ side r) :
    ∃ q, Piece F r q ∧ ∃ y ∈ side 0, Reaches G u q y := by
  induction r generalizing F u with
  | zero => exact ⟨[], ⟨rfl, by simp, by simp⟩, u, hu, rfl⟩
  | succ r ih =>
    have hroom : F.card < S := by omega
    obtain ⟨v, hv, hvF⟩ := exists_mem_notMem_of_card_lt_card (hroom.trans_le (step r u hu))
    obtain ⟨hside, huv⟩ := mem_filter.mp hv
    have hspace : (insert v F).card + r ≤ S := by have := card_insert_le v F; omega
    obtain ⟨q, hq, y, hy, hwalk⟩ := ih (insert v F) hspace v hside
    have hn : v ∉ q := fun h => hq.avoid v h (mem_insert_self ..)
    refine ⟨v :: q, ⟨by simp [hq.len], List.nodup_cons.mpr ⟨hn, hq.nodup⟩, ?_⟩, y, hy, huv, hwalk⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact hvF
    · exact fun hzF => hq.avoid z hzq (mem_insert_of_mem hzF)

/-- The two poles and both sets of shadow vertices must be avoided in every interior. -/
def anchors [DecidableEq V] (s w : V) (L X : Finset V) := insert s (insert w (L ∪ X))

theorem card_anchors [DecidableEq V] (s w : V) (L X : Finset V) :
    (anchors s w L X).card ≤ L.card + X.card + 2 := by
  unfold anchors
  have := card_insert_le s (insert w (L ∪ X))
  have := card_insert_le w (L ∪ X)
  have := card_union_le L X
  omega

/-- One branch for each future shadow edge, rooted at its left endpoint. -/
structure BranchTree [DecidableEq V] (G : SimpleGraph V) (h r : ℕ) (w : V) (X Y : Finset V) where
  s : V
  L : Finset V
  card_L : L.card = h
  st : s ≠ w
  separate : Disjoint L X
  outside : s ∉ L ∪ X ∧ w ∉ L ∪ X
  leftAdj : ∀ u ∈ L, G.Adj s u
  branch : V × V → List V
  packing : Packing (L ×ˢ X) (anchors s w L X) r branch
  reaches : ∀ e ∈ L ×ˢ X, ∃ y ∈ Y, Reaches G e.1 (branch e) y

theorem build_tree [DecidableEq V] [DecidableRel G.Adj] {h r S : ℕ} {w : V} {X Y Z : Finset V}
    (space : 2*h + 2 + h*h*r + r ≤ S) (hX : X.card = h) (hw : w ∉ X)
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (dY : ∀ y ∈ Y, S ≤ (Z.filter (G.Adj y)).card)
    (dZ : ∀ z ∈ Z, S ≤ (Y.filter (G.Adj z)).card) : Nonempty (BranchTree G h r w X Y) := by
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨z₀, hz₀⟩ := hZ
  have sz (n : ℕ) : S ≤ (shore Y Z n).card := by
    unfold shore; split
    · exact (dZ z₀ hz₀).trans (card_filter_le ..)
    · exact (dY y₀ hy₀).trans (card_filter_le ..)
  have step (n : ℕ) (u : V) (hu : u ∈ shore Y Z (n+1)) :
      S ≤ ((shore Y Z n).filter (G.Adj u)).card := by
    by_cases hn : n % 2 = 0
    · have hh : (n+1) % 2 ≠ 0 := by omega
      simpa [shore, hn] using dZ u (by simpa [shore, hh] using hu)
    · have hh : (n+1) % 2 = 0 := by omega
      simpa [shore, hn] using dY u (by simpa [shore, hh] using hu)
  let F₀ := insert w X
  have hf₀ : F₀.card ≤ h+1 := (card_insert_le w X).trans_eq (by rw [hX])
  obtain ⟨s, hs, hs₀⟩ := exists_mem_notMem_of_card_lt_card
    (show F₀.card < (shore Y Z (r+1)).card by have := sz (r+1); omega)
  have hsw : s ≠ w := by rintro rfl; exact hs₀ (mem_insert_self ..)
  have hsX : s ∉ X := fun hx => hs₀ (mem_insert_of_mem hx)
  let N := (shore Y Z r).filter (G.Adj s)
  have hN : S ≤ N.card := step r s hs
  have hcount : h ≤ (N \ F₀).card := by
    have := card_le_card_sdiff_add_card (s := N) (t := F₀); omega
  obtain ⟨L, hLN, hL⟩ := exists_subset_card_eq hcount
  have neigh (u : V) (hu : u ∈ L) : u ∈ shore Y Z r ∧ G.Adj s u :=
    mem_filter.mp (mem_sdiff.mp (hLN hu)).1
  have clean {u : V} (hu : u ∈ L) : u ∉ F₀ := (mem_sdiff.mp (hLN hu)).2
  have hsep : Disjoint L X := disjoint_left.mpr fun _ hu hx => clean hu (mem_insert_of_mem hx)
  have hout : s ∉ L ∪ X ∧ w ∉ L ∪ X :=
    ⟨notMem_union.mpr ⟨fun h => G.irrefl (neigh s h).2, hsX⟩,
     notMem_union.mpr ⟨fun h => clean h (mem_insert_self ..), hw⟩⟩
  let E := L ×ˢ X
  let F := anchors s w L X
  have hcE : E.card = h*h := by simp [E, hL, hX]
  have hcF : F.card ≤ 2*h+2 := by simpa [F, hL, hX, two_mul] using card_anchors s w L X
  let P (e : V × V) (q : List V) := ∃ y ∈ Y, Reaches G e.1 q y
  obtain ⟨f, hf, hP⟩ := pack E F r P (by
    intro e he U hU
    have hstart := (neigh _ (mem_product.mp he).1).1
    have room : U.card + r ≤ S := by rw [hcE] at hU; omega
    simpa [P, shore] using grow step r U room e.1 hstart)
  exact ⟨⟨s, L, hL, hsw, hsep, hout, fun u hu => (neigh u hu).2, f, hf, hP⟩⟩

end Ex571.RichEmbed
