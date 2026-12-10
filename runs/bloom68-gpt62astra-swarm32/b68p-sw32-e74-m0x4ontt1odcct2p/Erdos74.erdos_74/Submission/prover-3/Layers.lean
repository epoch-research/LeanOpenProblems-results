import Submission.Cover3

/-! # Decomposition into bipartite layers from odd closed walk transversals -/

open SimpleGraph

namespace Erdos74.Disproof

variable {V : Type*}

noncomputable def edgeEndpoints (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

theorem card_edgeEndpoints (F : Finset (Sym2 V)) : (edgeEndpoints F).card ≤ F.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> decide)

theorem left_mem_edgeEndpoints {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) :
    x ∈ edgeEndpoints F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical
  exact Nat.rec (edgeEndpoints (E 0)) fun i s => s ∪ edgeEndpoints (E (i+1))

theorem centers_mono (E : ℕ → Finset (Sym2 V)) : Monotone (centers E) := by
  classical
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left

theorem edgeEndpoints_subset_centers (E : ℕ → Finset (Sym2 V)) (i : ℕ) :
    edgeEndpoints (E i) ⊆ centers E i := by
  classical
  cases i with
  | zero => exact Finset.Subset.rfl
  | succ i => exact Finset.subset_union_right

theorem left_mem_centers {E : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (h : s(x,y) ∈ E i) :
    x ∈ centers E i := edgeEndpoints_subset_centers E i (left_mem_edgeEndpoints h)

theorem card_centers {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (centers E i).card ≤ i*(i+1) := by
  classical
  induction i with
  | zero => exact (card_edgeEndpoints (E 0)).trans (by have := hc 0; omega)
  | succ i ih =>
    calc
      _ ≤ (centers E i).card + (edgeEndpoints (E (i+1))).card := Finset.card_union_le _ _
      _ ≤ i*(i+1) + (i+1)*2 := Nat.add_le_add ih ((card_edgeEndpoints _).trans (Nat.mul_le_mul_right _ (hc _)))
      _ = _ := by ring

theorem centers_zero {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) : centers E 0 = ∅ :=
  Finset.card_eq_zero.mp (Nat.le_zero.mp (card_centers hc 0))

def walkBall (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {x | ∃ z ∈ S, ∃ p : G.Walk z x, p.length ≤ r}

lemma subset_walkBall (G : SimpleGraph V) (S : Set V) (r : ℕ) : S ⊆ walkBall G S r :=
  fun x hx => ⟨x, hx, Walk.nil, Nat.zero_le r⟩

lemma walkBall_mono (G : SimpleGraph V) {S T : Set V} {r q : ℕ}
    (hS : S ⊆ T) (hr : r ≤ q) : walkBall G S r ⊆ walkBall G T q := by
  rintro x ⟨z, hz, p, hp⟩
  exact ⟨z, hS hz, p, hp.trans hr⟩

lemma walkBall_step (G : SimpleGraph V) {S T : Set V} {r : ℕ} (hS : S ⊆ T) {x y : V}
    (hx : x ∈ walkBall G S r) (hxy : G.Adj x y) : y ∈ walkBall G T (r+1) := by
  obtain ⟨z, hz, p, hp⟩ := hx
  exact ⟨z, hS hz, p.concat hxy, by simpa using Nat.add_le_add_right hp 1⟩

private lemma truncate_from (G : SimpleGraph V) {S : Set V} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ S) {x z : V}
    (p : G.Walk x z) (hz : z ∈ S) :
    ∃ a ∈ S, ∃ q : (G.deleteEdges E).Walk x a, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hz, Walk.nil, le_rfl⟩
  | @cons x y z h p ih =>
    by_cases hE : s(x,y) ∈ E
    · exact ⟨x, he hE, Walk.nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, q, hq⟩ := ih hz
      exact ⟨a, ha, Walk.cons (deleteEdges_adj.mpr ⟨h, hE⟩) q, by simpa using hq⟩

lemma walkBall_transfer (G : SimpleGraph V) {S : Set V} {r : ℕ} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ S) : walkBall G S r ⊆ walkBall (G.deleteEdges E) S r := by
  rintro x ⟨z, hz, p, hp⟩
  obtain ⟨a, ha, q, hq⟩ := truncate_from G E he p.reverse hz
  exact ⟨a, ha, q.reverse, by simpa using hq.trans (p.length_reverse.le.trans hp)⟩

theorem layeredColorable (G : SimpleGraph V) (B : ℕ → Set V)
    (nbr : ∀ {i x y}, x ∈ B i → G.Adj x y → y ∈ B (i+1))
    (base : (G.induce (B 0)).Colorable 2)
    (step : ∀ i, (G.induce (B (i+1) \ B i)).Colorable 2)
    (outc : (G.induce (⋃ i, B i)ᶜ).Colorable 2) : G.Colorable 4 := by
  classical
  let U : Set V := ⋃ i, B i
  let existsLevel (x : U) : ∃ n, x.val ∈ B n := Set.mem_iUnion.mp x.property
  let lev (x : U) : ℕ := Nat.find (existsLevel x)
  have atLev (x : U) : (x : V) ∈ B (lev x) := Nat.find_spec (existsLevel x)
  let band : ℕ → Set V
    | 0 => B 0
    | i+1 => B (i+1) \ B i
  have hb (i : ℕ) : (G.induce (band i)).Colorable 2 := by
    cases i with
    | zero => exact base
    | succ i => exact step i
  have inBand (x : U) : (x : V) ∈ band (lev x) := by
    cases e : lev x with
    | zero => simpa [band, e] using atLev x
    | succ i =>
      refine ⟨by simpa [e] using atLev x, ?_⟩
      exact Nat.find_min (existsLevel x) (show i < lev x by omega)
  let c (i : ℕ) (x : V) : Fin 2 :=
    if h : x ∈ band i then (hb i).some ⟨x,h⟩ else 0
  have hc (i : ℕ) {x y : V} (hx : x ∈ band i) (hy : y ∈ band i) (hxy : G.Adj x y) :
      c i x ≠ c i y := by
    simpa [c, hx, hy] using (hb i).some.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) hxy
  let color (x : U) : Fin 4 :=
    ⟨2 * (lev x % 2) + (c (lev x) x).val, by have := (c (lev x) x).isLt; omega⟩
  have jump {x y : U} (hxy : G.Adj x.val y.val) : lev y ≤ lev x + 1 :=
    Nat.find_min' _ (nbr (atLev x) hxy)
  have valid {x y : U} (hxy : G.Adj x.val y.val) : color x ≠ color y := by
    intro heq
    have eqval := congrArg Fin.val heq
    change 2 * (lev x % 2) + (c (lev x) x).val = 2 * (lev y % 2) + (c (lev y) y).val at eqval
    have h1 := jump hxy
    have h2 := jump hxy.symm
    have hx2 := (c (lev x) x).isLt
    have hy2 := (c (lev y) y).isLt
    have hl : lev x = lev y := by omega
    have hine : (y : V) ∈ band (lev x) := hl ▸ inBand y
    apply hc (lev x) (inBand x) hine hxy
    exact Fin.ext (by rw [← hl] at eqval; omega)
  let co := outc.some
  let global (x : V) : Fin 4 := if hx : x ∈ U then color ⟨x,hx⟩ else (co ⟨x,hx⟩).castLE (by decide)
  refine ⟨Coloring.mk global fun {x y} hxy ↦ ?_⟩
  have stable {a b : V} (ha : a ∈ U) (hab : G.Adj a b) : b ∈ U := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨_, nbr hi hab⟩
  by_cases hx : x ∈ U
  · have hy := stable hx hxy
    simpa only [global, dif_pos hx, dif_pos hy] using (valid (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) hxy)
  · have hy : y ∉ U := fun hy ↦ hx (stable hy hxy.symm)
    simp only [global, dif_neg hx, dif_neg hy]
    intro heq
    exact co.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) hxy (Fin.ext (congrArg (@Fin.val 4) heq))

theorem exteriorColorable (G : SimpleGraph V) (B : ℕ → Set V) (E : ℕ → Finset (Sym2 V))
    (L : ℕ → ℕ) (unbounded : ∀ m, ∃ i, m ≤ L i)
    (covered : ∀ {i x y}, s(x,y) ∈ E i → x ∈ B i)
    (noOdd : ∀ i x (w : (G.deleteEdges (E i : Set (Sym2 V))).Walk x x),
      w.length ≤ L i → Even w.length) :
    (G.induce (⋃ i, B i)ᶜ).Colorable 2 := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x w
  obtain ⟨i, hi⟩ := unbounded w.length
  let emb : G.induce (⋃ i, B i)ᶜ →g G.deleteEdges (E i : Set (Sym2 V)) :=
    ⟨Subtype.val, fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab, fun he ↦ a.property <|
      Set.mem_iUnion.mpr ⟨i, covered he⟩⟩⟩
  simpa only [Walk.length_map] using noOdd i _ (w.map emb) (by simpa only [Walk.length_map])

open Filter

theorem exists_slow_schedule (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i := by
  classical
  have h : ∀ n : ℕ, ∃ i, n ≤ max i (B i) := fun n => ⟨n, le_max_left _ _⟩
  let f : ℕ → ℕ := fun n => Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup (fun i => max i (B i))
    refine ⟨M + 1, fun n hn => ?_⟩
    by_contra! hlt
    have hle : max (f n) (B (f n)) ≤ M :=
      Finset.le_sup (f := fun i => max i (B i)) (Finset.mem_range.mpr hlt)
    have hspec : n ≤ max (f n) (B (f n)) := Nat.find_spec (h n)
    omega
  · intro i n hn
    exact Nat.find_min' (h n) (hn.trans (le_max_right i (B i)))

def stageRadius (i : ℕ) : ℕ := 100 * (i + 2)^4

theorem self_le_stageRadius (i : ℕ) : i ≤ stageRadius i := by
  unfold stageRadius
  ring_nf
  omega

theorem cover_le_stageRadius {i m : ℕ} (hm : m ≤ 2 * (i + 2)^2) :
    (4 * (i + 1) + 4) * (m + 1) ≤ stageRadius i := by
  calc
    _ ≤ (4 * (i + 1) + 4) * (2 * (i + 2)^2 + 1) := by gcongr
    _ ≤ _ := by unfold stageRadius; ring_nf; omega

/-- Construct annuli from cumulative sets of endpoints of sparse edge deletions. -/
theorem colorable_of_transversals (G : SimpleGraph V)
    (h : ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ v (p : (G.deleteEdges ↑E).Walk v v), p.length ≤ stageRadius i → Even p.length) : G.Colorable 4 := by
  classical
  choose E hE heven using h
  let B (i : ℕ) := walkBall G ((centers E i) : Set V) i
  have hend {i : ℕ} {x y : V} (hxy : s(x,y) ∈ E i) : x ∈ B i :=
    subset_walkBall G _ i (left_mem_centers hxy)
  apply layeredColorable G B
  · intro i x y hx hxy
    exact walkBall_step G (Finset.coe_subset.mpr ((centers_mono E) (Nat.le_succ i))) hx hxy
  · have hem : B 0 = ∅ := by ext x; simp [B, walkBall, centers_zero hE]
    rw [hem]
    exact ⟨.ofIsEmpty⟩
  · intro i
    let S := B (i+1) \ B i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    have hcover (x : V) (hx : x ∈ S) : ∃ c ∈ centers E (i+1), ∃ p : H.Walk c x, p.length ≤ i+1 := by
      apply walkBall_transfer G (↑(E i)) _ hx.1
      intro a b hab
      exact (centers_mono E (Nat.le_succ i)) (left_mem_centers hab)
    have hbi : (H.induce S).IsBipartite := E74Work.covered_bipartite H S (centers E _) _ _ hcover
        (cover_le_stageRadius ((card_centers hE (i+1)).trans (by nlinarith)))
        (fun v p hp => by have hh := heven i v p hp; rw [Nat.even_iff] at hh; rw [Nat.odd_iff]; omega)
    obtain ⟨c⟩ := hbi
    refine ⟨Coloring.mk (fun v => c v) ?_⟩
    intro x y hxy
    exact c.valid (deleteEdges_adj.mpr ⟨hxy, fun he => x.property.2 (hend he)⟩)
  · exact exteriorColorable G B E stageRadius (fun m => ⟨m, self_le_stageRadius m⟩) (fun he => hend he) heven

end Erdos74.Disproof
