import Submission.Basic

/-!
# Confined four-color repair

A local supply of small binary defect covers gives a four-coloring.  The geometric
clustering assertion is an explicit hypothesis, so the repair proof is independent
of its construction.  All restrictions are spanning graphs and all neighborhoods
use extended graph distance.
-/

namespace Erdos74Proof

universe u
variable {V : Type u}

namespace Repair

lemma near_mem (H : SimpleGraph V) (S : Finset V) (r : ℕ) {x : V}
    (hx : x ∈ S) : Near H S r x :=
  ⟨x, hx, by simp⟩

lemma near_mono {H : SimpleGraph V} {S : Finset V} {a b : ℕ} {x : V}
    (hab : a ≤ b) (hx : Near H S a x) : Near H S b x := by
  obtain ⟨z, hz, hzx⟩ := hx
  exact ⟨z, hz, hzx.trans (by exact_mod_cast hab)⟩

lemma near_add {H : SimpleGraph V} {S : Finset V} {a b : ℕ} {x y : V}
    (hx : Near H S a x) (hxy : H.edist x y ≤ (b : ℕ∞)) :
    Near H S (a + b) y := by
  obtain ⟨z, hz, hzx⟩ := hx
  refine ⟨z, hz, (H.edist_triangle (v := x)).trans ?_⟩
  simpa only [Nat.cast_add] using add_le_add hzx hxy

lemma near_adj {H : SimpleGraph V} {S : Finset V} {a : ℕ} {x y : V}
    (hx : Near H S a x) (hxy : H.Adj x y) : Near H S (a + 1) y :=
  near_add hx (by simp [SimpleGraph.edist_eq_one_iff_adj.mpr hxy])

/-- The union of `m` intervals of length `m` cannot cover `s > m²` thresholds. -/
lemma exists_safe_threshold (T : Finset V) (d : V → ℕ) {s : ℕ}
    (hsmall : T.card ^ 2 < s) :
    ∃ j < s, ∀ x ∈ T, d x ≤ j → d x + T.card ≤ j := by
  classical
  let bad := T.biUnion (fun x => Finset.Ico (d x) (d x + T.card))
  have hbad : bad.card ≤ T.card ^ 2 := by
    simpa [bad, pow_two] using
      Finset.card_biUnion_le_card_mul T
        (fun x => Finset.Ico (d x) (d x + T.card)) T.card
        (fun x _ => by simp)
  obtain ⟨j, hj, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (Finset.range s).card by simpa using hbad.trans_lt hsmall)
  refine ⟨j, Finset.mem_range.mp hj, ?_⟩
  intro x hx hdx
  by_contra h
  apply hgood
  exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Ico.mpr ⟨hdx, by omega⟩⟩

/-- A safe threshold expressed solely with finite extended-distance neighborhoods. -/
lemma exists_safe_radius (H : SimpleGraph V) (S T : Finset V) {s : ℕ}
    (hsmall : T.card ^ 2 < s) :
    ∃ j < s, ∀ x ∈ T, Near H S j x →
      ∃ d : ℕ, Near H S d x ∧ d + T.card ≤ j := by
  classical
  let depth (x : V) : ℕ :=
    if hx : ∃ n : ℕ, Near H S n x then Nat.find hx else 0
  obtain ⟨j, hj, hsafe⟩ := exists_safe_threshold T depth hsmall
  refine ⟨j, hj, ?_⟩
  intro x hx hxj
  have hex : ∃ n : ℕ, Near H S n x := ⟨j, hxj⟩
  have hd : depth x = Nat.find hex := by simp [depth, hex]
  refine ⟨depth x, ?_, hsafe x hx ?_⟩
  · rw [hd]
    exact Nat.find_spec hex
  · rw [hd]
    exact Nat.find_min' hex hxj

lemma cluster_radius_le {s : ℕ} (hs : 0 < s) :
    (2 * (s - 1) + 1) * s ≤ 2 * s ^ 2 := by
  have : s - 1 + 1 = s := by omega
  nlinarith

lemma small_cover_square {m n s : ℕ} (hmn : m ≤ n)
    (hlocal : 2 * n ^ 4 < 2 * s ^ 2) : m ^ 2 < s := by
  by_contra! h
  have h₁ := Nat.pow_le_pow_left hmn 4
  have h₂ := Nat.pow_le_pow_left h 2
  nlinarith

/-- Swapping the two binary palettes is an involution. -/
def swapPalette (p : Bool × Bool) : Bool × Bool := (!p.1, p.2)

lemma swapPalette_injective : Function.Injective swapPalette := by
  apply Function.Involutive.injective
  intro p
  cases p
  simp [swapPalette]

/-- A patch uses the opposite palette on its boundary.  More precisely, an
old-palette vertex has every neighbor inside the patch. -/
structure Patch (H : SimpleGraph V) (S : Finset V) (label : V → V) (z : V) where
  region : Set V
  color : V → Bool × Bool
  inside : ∀ {x}, x ∈ region → Near H S (S.card - 1) x ∧ label x = z
  covers : ∀ {x}, x ∈ S → label x = z → x ∈ region
  proper : Proper (restrict H region) color
  boundary : ∀ {x y}, x ∈ region → H.Adj x y → (color x).1 = false → y ∈ region

/-- Patches in edge-separated fibers glue without spending additional colors. -/
lemma glue_patches (H : SimpleGraph V) (h : V → Bool) (S : Finset V)
    (hS : DefectCover H h S) (label : V → V)
    (hlabel : ∀ x y, H.Adj x y → Near H S (S.card - 1) x →
      Near H S (S.card - 1) y → label x = label y)
    (patch : ∀ z, Patch H S label z) :
    ∃ c : V → Bool × Bool, Proper H c ∧
      ∀ x, ¬ Near H S (S.card - 1) x → c x = (false, h x) := by
  classical
  let c (x : V) : Bool × Bool :=
    if x ∈ (patch (label x)).region then (patch (label x)).color x else (false, h x)
  have hon (z x : V) (hx : x ∈ (patch z).region) : c x = (patch z).color x := by
    have hl := ((patch z).inside hx).2
    dsimp only [c]
    rw [hl, if_pos hx]
  have hselected (z x : V) (hx : x ∈ (patch z).region) :
      x ∈ (patch (label x)).region := by
    rw [((patch z).inside hx).2]
    exact hx
  have hout {x y : V} (hxy : H.Adj x y)
      (hx : x ∈ (patch (label x)).region) (hy : y ∉ (patch (label y)).region) :
      c x ≠ c y := by
    intro heq
    have hcy : c y = (false, h y) := by simp only [c, if_neg hy]
    have hpal : ((patch (label x)).color x).1 = false := by
      simpa only [hon (label x) x hx, hcy] using congrArg Prod.fst heq
    exact hy (hselected (label x) y ((patch (label x)).boundary hx hxy hpal))
  refine ⟨c, ?_, ?_⟩
  · intro x y hxy heq
    by_cases hx : x ∈ (patch (label x)).region
    · by_cases hy : y ∈ (patch (label y)).region
      · have hl := hlabel x y hxy ((patch (label x)).inside hx).1
          ((patch (label y)).inside hy).1
        have hy' : y ∈ (patch (label x)).region := by
          rw [hl]
          exact hy
        exact (patch (label x)).proper ⟨hxy, hx, hy'⟩
          ((hon (label x) x hx).symm.trans (heq.trans (hon (label x) y hy')))
      · exact hout hxy hx hy heq
    · by_cases hy : y ∈ (patch (label y)).region
      · exact hout hxy.symm hy hx heq.symm
      · have hcx : c x = (false, h x) := by simp only [c, if_neg hx]
        have hcy : c y = (false, h y) := by simp only [c, if_neg hy]
        have hbin : h x = h y := by
          simpa only [hcx, hcy] using congrArg Prod.snd heq
        rcases hS hxy hbin with hxS | hyS
        · exact hx ((patch (label x)).covers hxS rfl)
        · exact hy ((patch (label y)).covers hyS rfl)
  · intro x hx
    have hx' : x ∉ (patch (label x)).region :=
      fun hmem => hx ((patch (label x)).inside hmem).1
    simp only [c, if_neg hx']

/-- Construct one patch by applying a smaller confined repair inside a safe layer. -/
lemma make_patch (G H : SimpleGraph V) (hHG : H ≤ G) (S : Finset V)
    (hs : 0 < S.card) (label : V → V)
    (hbound : ∀ x, Near H S (S.card - 1) x →
      H.edist (label x) x ≤ (((2 * (S.card - 1) + 1) * S.card : ℕ) : ℕ∞))
    (hlabel : ∀ x y, H.Adj x y → Near H S (S.card - 1) x →
      Near H S (S.card - 1) y → label x = label y)
    (local_covers : ∀ (v : V) (R : ℕ), 0 < R →
      ∃ g : V → Bool, ∃ T : Finset V,
        DefectCover (restrict G {x | G.edist v x ≤ (R : ℕ∞)}) g T ∧
          2 * T.card ^ 4 < R)
    (ih : ∀ (J : SimpleGraph V), J ≤ G → ∀ (g : V → Bool) (T : Finset V),
      T.card < S.card → DefectCover J g T →
      ∃ c : V → Bool × Bool, Proper J c ∧
        ∀ x, ¬ Near J T (T.card - 1) x → c x = (false, g x))
    (z : V) : Nonempty (Patch H S label z) := by
  classical
  let K : Set V := {x | Near H S (S.card - 1) x ∧ label x = z}
  have hR : 0 < 2 * S.card ^ 2 := by positivity
  obtain ⟨g, T₀, hT₀, hsize⟩ := local_covers z (2 * S.card ^ 2) hR
  have hKB (x : V) (hx : x ∈ K) :
      G.edist z x ≤ ((2 * S.card ^ 2 : ℕ) : ℕ∞) := by
    calc
      G.edist z x ≤ H.edist z x := SimpleGraph.edist_anti hHG
      _ = H.edist (label x) x := by rw [hx.2]
      _ ≤ (((2 * (S.card - 1) + 1) * S.card : ℕ) : ℕ∞) := hbound x hx.1
      _ ≤ ((2 * S.card ^ 2 : ℕ) : ℕ∞) := by exact_mod_cast cluster_radius_le hs
  let T := T₀.filter (fun x => x ∈ K)
  have hTK : DefectCover (restrict H K) g T := by
    intro x y hxy heq
    rcases hT₀ ⟨hHG hxy.1, hKB x hxy.2.1, hKB y hxy.2.2⟩ heq with hx | hy
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hxy.2.1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hy, hxy.2.2⟩)
  have hm : T.card ^ 2 < S.card :=
    small_cover_square (Finset.card_filter_le _ _) hsize
  have hlt : T.card < S.card :=
    (Nat.le_self_pow (n := 2) (by decide) T.card).trans_lt hm
  obtain ⟨j, hj, hsafe⟩ := exists_safe_radius H S T hm
  let U : Set V := {x | Near H S j x ∧ label x = z}
  have hUK : U ⊆ K := by
    intro x hx
    exact ⟨near_mono (by omega) hx.1, hx.2⟩
  let T' := T.filter (fun x => x ∈ U)
  have hT'T : T'.card ≤ T.card := Finset.card_filter_le _ _
  have hT' : DefectCover (restrict H U) g T' := by
    intro x y hxy heq
    rcases hTK ⟨hxy.1, hUK hxy.2.1, hUK hxy.2.2⟩ heq with hx | hy
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hxy.2.1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hy, hxy.2.2⟩)
  obtain ⟨ψ, hψ, hconf⟩ := ih (restrict H U) ((restrict_le H U).trans hHG)
    g T' (hT'T.trans_lt hlt) hT'
  let color (x : V) := swapPalette (ψ x)
  refine ⟨⟨U, color, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact hUK hx
  · intro x hx hxl
    exact ⟨near_mem H S j hx, hxl⟩
  · intro x y hxy heq
    exact hψ hxy (swapPalette_injective heq)
  · intro y w hy hyw hpal
    have hrec : Near (restrict H U) T' (T'.card - 1) y := by
      by_contra hyoutside
      have hc := hconf y hyoutside
      simp [color, swapPalette, hc] at hpal
    obtain ⟨x, hx, hxy⟩ := hrec
    have hTx : x ∈ T := (Finset.mem_filter.mp hx).1
    have hxU : x ∈ U := (Finset.mem_filter.mp hx).2
    obtain ⟨d, hd, hdj⟩ := hsafe x hTx hxU.1
    have hpos : 0 < T'.card := Finset.card_pos.mpr ⟨x, hx⟩
    have hxyH : H.edist x y ≤ ((T'.card - 1 : ℕ) : ℕ∞) :=
      (SimpleGraph.edist_anti (restrict_le H U)).trans hxy
    have hwj : Near H S j w :=
      near_mono (by omega) (near_adj (near_add hd hxyH) hyw)
    have hyX : Near H S (S.card - 1) y := (hUK hy).1
    have hwX : Near H S (S.card - 1) w := near_mono (by omega) hwj
    exact ⟨hwj, (hlabel y w hyw hyX hwX).symm.trans hy.2⟩

end Repair

/-- Every binary defect cover admits a four-color repair confined to its
`(|S| - 1)`-neighborhood, simultaneously for all spanning subgraphs of the host.
No finiteness of the ambient vertex type is needed for this invariant. -/
theorem confined_four_color_repair (G : SimpleGraph V)
    (clusters : ∀ (H : SimpleGraph V) (S : Finset V) (r : ℕ),
      ∃ label : V → V,
        (∀ x, Near H S r x → label x ∈ S ∧
          H.edist (label x) x ≤ (((2 * r + 1) * S.card : ℕ) : ℕ∞)) ∧
        (∀ x y, H.Adj x y → Near H S r x → Near H S r y → label x = label y))
    (local_covers : ∀ (v : V) (R : ℕ), 0 < R →
      ∃ g : V → Bool, ∃ T : Finset V,
        DefectCover (restrict G {x | G.edist v x ≤ (R : ℕ∞)}) g T ∧
          2 * T.card ^ 4 < R)
    (H : SimpleGraph V) (hHG : H ≤ G) (h : V → Bool) (S : Finset V)
    (hS : DefectCover H h S) :
    ∃ c : V → Bool × Bool, Proper H c ∧
      ∀ x, ¬ Near H S (S.card - 1) x → c x = (false, h x) := by
  classical
  suffices main : ∀ s : ℕ, ∀ (H : SimpleGraph V), H ≤ G →
      ∀ (h : V → Bool) (S : Finset V), S.card = s → DefectCover H h S →
      ∃ c : V → Bool × Bool, Proper H c ∧
        ∀ x, ¬ Near H S (S.card - 1) x → c x = (false, h x) by
    exact main S.card H hHG h S rfl hS
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro H hHG h S hcard hS
    by_cases hempty : S.card = 0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp hempty
      refine ⟨fun x => (false, h x), ?_, fun _ _ => rfl⟩
      intro x y hxy heq
      rcases hS hxy (congrArg Prod.snd heq) with hx | hy
      · simp [hSempty] at hx
      · simp [hSempty] at hy
    · have hs : 0 < S.card := Nat.pos_of_ne_zero hempty
      obtain ⟨label, hbound, hlabel⟩ := clusters H S (S.card - 1)
      have hrec : ∀ (J : SimpleGraph V), J ≤ G →
          ∀ (g : V → Bool) (T : Finset V), T.card < S.card → DefectCover J g T →
          ∃ c : V → Bool × Bool, Proper J c ∧
            ∀ x, ¬ Near J T (T.card - 1) x → c x = (false, g x) := by
        intro J hJG g T hlt hT
        exact ih T.card (by omega) J hJG g T rfl hT
      have patches (z : V) : Nonempty (Repair.Patch H S label z) :=
        Repair.make_patch G H hHG S hs label (fun x hx => (hbound x hx).2)
          hlabel local_covers hrec z
      exact Repair.glue_patches H h S hS label hlabel
        (fun z => Classical.choice (patches z))

/-- If every positive-radius host ball has a binary defect cover of size `t`
with `2 t⁴ < R`, the finite host graph is four-colorable. -/
theorem colorable_four_of_local_covers [Fintype V] (G : SimpleGraph V)
    (clusters : ∀ (H : SimpleGraph V) (S : Finset V) (r : ℕ),
      ∃ label : V → V,
        (∀ x, Near H S r x → label x ∈ S ∧
          H.edist (label x) x ≤ (((2 * r + 1) * S.card : ℕ) : ℕ∞)) ∧
        (∀ x y, H.Adj x y → Near H S r x → Near H S r y → label x = label y))
    (local_covers : ∀ (v : V) (R : ℕ), 0 < R →
      ∃ g : V → Bool, ∃ T : Finset V,
        DefectCover (restrict G {x | G.edist v x ≤ (R : ℕ∞)}) g T ∧
          2 * T.card ^ 4 < R) : G.Colorable 4 := by
  classical
  have hcover : DefectCover G (fun _ => false) Finset.univ := by
    intro x y _ _
    exact Or.inl (Finset.mem_univ x)
  obtain ⟨c, hc, _⟩ := confined_four_color_repair G clusters local_covers
    G le_rfl (fun _ => false) Finset.univ hcover
  let e : (Bool × Bool) ≃ Fin 4 := by simpa using Fintype.equivFin (Bool × Bool)
  exact ⟨SimpleGraph.Coloring.mk (fun x => e (c x))
    (fun hxy heq => hc hxy (e.injective heq))⟩

end Erdos74Proof
