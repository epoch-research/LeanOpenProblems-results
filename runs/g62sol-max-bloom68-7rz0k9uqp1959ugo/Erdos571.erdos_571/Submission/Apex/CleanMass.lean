import Submission.Apex.TransferInterfaces

/-!
# Clean-path mass from critical-path bounds

Choose the good layers in increasing order, then charge a nonclean path to a
shortest nongood subpath. The two ends of an extension of a pinned subpath
can be counted independently, even though their concatenation must be simple.
-/

namespace Apex

open Finset SimpleGraph
open scoped BigOperators Classical

set_option autoImplicit false

private theorem admissible_congr_lt {W : Type*} {G : SimpleGraph W}
    {Good Good' : ℕ → W → List W → Prop} {t : ℕ}
    (h : ∀ u, 0 < u → u < t → Good u = Good' u) :
    CriticalFamily.Admissible G Good t = CriticalFamily.Admissible G Good' t := by
  funext x p
  apply propext
  constructor <;> rintro ⟨hp, hs⟩ <;> refine ⟨hp, ?_⟩ <;>
    intro pre mid post he hpos hlt
  · rw [← h _ hpos hlt]
    exact hs pre mid post he hpos hlt
  · rw [h _ hpos hlt]
    exact hs pre mid post he hpos hlt

section Layers

variable {W : Type*} [Fintype W]

private theorem fibre_congr_layer {P Q : ℕ → W → List W → Prop} {t : ℕ}
    (h : P t = Q t) (x y : W) : CriticalFamily.fibre P t x y = CriticalFamily.fibre Q t x y := by
  ext p
  simp only [CriticalFamily.mem_fibre, h]

/-- The paths allowed into a new layer at its chosen cutoff. -/
private def light (G : SimpleGraph W) (Good : ℕ → W → List W → Prop)
    (t cut : ℕ) (x : W) (p : List W) : Prop :=
  CriticalFamily.Admissible G Good t x p ∧
    (CriticalFamily.fibre (CriticalFamily.Admissible G Good) t x (p.getLastD x)).card ≤ cut

private theorem light_congr {G : SimpleGraph W} {Good Good' : ℕ → W → List W → Prop}
    {t cut : ℕ}
    (h : CriticalFamily.Admissible G Good t = CriticalFamily.Admissible G Good' t) :
    light G Good t cut = light G Good' t cut := by
  funext x p
  unfold light
  rw [fibre_congr_layer h, h]

private theorem criticalPaths_congr {G : SimpleGraph W} {Good Good' : ℕ → W → List W → Prop}
    {t cut : ℕ}
    (h : CriticalFamily.Admissible G Good t = CriticalFamily.Admissible G Good' t) :
    criticalPaths G Good t cut = criticalPaths G Good' t cut := by
  ext p
  simp only [mem_criticalPaths, fibre_congr_layer h, h]

private theorem card_fibre_le_cut {G : SimpleGraph W} {Good P : ℕ → W → List W → Prop}
    {t cut : ℕ} (hP : ∀ x p, P t x p ↔ light G Good t cut x p) (x y : W) :
    (CriticalFamily.fibre P t x y).card ≤ cut := by
  let A := CriticalFamily.fibre (CriticalFamily.Admissible G Good) t x y
  have hmem (p : List W) (hp : p ∈ CriticalFamily.fibre P t x y) :
      p ∈ A ∧ A.card ≤ cut := by
    obtain ⟨hlen, hp, hy⟩ := CriticalFamily.mem_fibre.mp hp
    obtain ⟨hadm, hcut⟩ := (hP x p).mp hp
    exact ⟨CriticalFamily.mem_fibre.mpr ⟨hlen, hadm, hy⟩, by simpa only [hy] using hcut⟩
  by_cases hA : A.card ≤ cut
  · exact (card_le_card (fun p hp ↦ (hmem p hp).1)).trans hA
  · rw [eq_empty_iff_forall_notMem.mpr (fun p hp ↦ hA (hmem p hp).2), card_empty]
    exact Nat.zero_le _

private theorem card_edge_fibre_le (Good : ℕ → W → List W → Prop) (x y : W) :
    (CriticalFamily.fibre Good 1 x y).card ≤ 1 := by
  suffices CriticalFamily.fibre Good 1 x y ⊆ ({[y]} : Finset (List W)) by
    simpa using card_le_card this
  intro p hp
  obtain ⟨hlen, _, hy⟩ := CriticalFamily.mem_fibre.mp hp
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hlen
  simpa using hy

/-- A host's good layers, with uniform cutoffs, the common cap, and the
critical-path bounds certified at each layer. -/
private structure GoodLayers (G : SimpleGraph W) (d ε : ℝ)
    (Good : ℕ → W → List W → Prop) (cut : ℕ → ℕ) (m B : ℕ) : Prop where
  edge : ∀ x p, Good 1 x p ↔ PathFrom G x 1 p
  light_iff : ∀ t, 2 ≤ t → t ≤ m → ∀ x p, Good t x p ↔ light G Good t (cut t) x p
  cap : ∀ t, 0 < t → t ≤ m → ∀ x y, (CriticalFamily.fibre Good t x y).card ≤ B
  sparse : ∀ t, 2 ≤ t → t ≤ m →
    ((criticalPaths G Good t (cut t)).card : ℝ) ≤ ε * (Fintype.card W : ℝ) * d^t

end Layers

/-- At step `m+2`, choose the cutoff using the common bound for the first
`m+1` layers. Changing that one layer leaves earlier admissibility and
criticality tests unchanged. -/
private theorem exists_goodLayers {U : Type*} {H : SimpleGraph U} {L : ℕ} {K ε : ℝ}
    (hcrit : CriticalEstimate H L K) (hε : 0 < ε) (m : ℕ) (hm : m+1 ≤ L) :
    ∃ (cut : ℕ → ℕ) (B : ℕ) (d₀ : ℝ), 0 < B ∧ 0 < d₀ ∧
      ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj],
        H.Free G → ∀ d : ℝ, d₀ ≤ d → (∀ v, (G.degree v : ℝ) ≤ K*d) →
        ∃ Good : ℕ → W → List W → Prop, GoodLayers G d ε Good cut (m+1) B := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1, 1, 1, by norm_num, by norm_num, ?_⟩
    intro W _ _ G _ _ d _ _
    refine ⟨fun t x p ↦ t = 1 ∧ PathFrom G x 1 p, ?_, ?_, ?_, ?_⟩
    · simp
    · intro t ht ht'
      omega
    · intro t ht ht' x y
      have : t = 1 := by omega
      subst t
      exact card_edge_fibre_le _ x y
    · intro t ht ht'
      omega
  | succ m ih =>
    let t := m+2
    obtain ⟨cut, B, d₀, hB, hd₀, hlayers⟩ := ih (by omega)
    obtain ⟨limit, D, hD, hestimate⟩ := hcrit t (by dsimp [t]; omega) hm B hB ε hε
    let cut' (u : ℕ) := if u = t then limit else cut u
    refine ⟨cut', max B limit, max d₀ D, hB.trans_le (le_max_left _ _),
      hd₀.trans_le (le_max_left _ _), ?_⟩
    intro W _ _ G _ hfree d hd hdeg
    obtain ⟨Good, hgood⟩ := hlayers G hfree d ((le_max_left _ _).trans hd) hdeg
    let Good' (u : ℕ) : W → List W → Prop := if u = t then light G Good u limit else Good u
    have hsame (u : ℕ) (hu : u < t) : Good' u = Good u := if_neg (ne_of_lt hu)
    have hcut (u : ℕ) (hu : u < t) : cut' u = cut u := if_neg (ne_of_lt hu)
    have hAdm (u : ℕ) (hu : u ≤ t) :
        CriticalFamily.Admissible G Good' u = CriticalFamily.Admissible G Good u :=
      admissible_congr_lt (fun v _ hv ↦ hsame v (hv.trans_le hu))
    have hnew (x : W) (p : List W) : Good' t x p ↔ light G Good t limit x p := by
      dsimp only [Good']
      rw [if_pos rfl]
    refine ⟨Good', ?_, ?_, ?_, ?_⟩
    · rw [hsame 1 (by dsimp [t]; omega)]
      exact hgood.edge
    · intro u hu hut x p
      change u ≤ t at hut
      rcases hut.lt_or_eq with hlt | rfl
      · rw [hsame u hlt, hcut u hlt, light_congr (hAdm u hlt.le)]
        exact hgood.light_iff u hu (by dsimp [t] at hlt; omega) x p
      · rw [show cut' t = limit from if_pos rfl, light_congr (hAdm t le_rfl)]
        exact hnew x p
    · intro u hu hut x y
      change u ≤ t at hut
      rcases hut.lt_or_eq with hlt | rfl
      · rw [fibre_congr_layer (hsame u hlt)]
        exact (hgood.cap u hu (by dsimp [t] at hlt; omega) x y).trans (le_max_left _ _)
      · exact (card_fibre_le_cut hnew x y).trans (le_max_right _ _)
    · intro u hu hut
      change u ≤ t at hut
      rcases hut.lt_or_eq with hlt | rfl
      · rw [hcut u hlt, criticalPaths_congr (hAdm u hlt.le)]
        exact hgood.sparse u hu (by dsimp [t] at hlt; omega)
      · rw [show cut' t = limit from if_pos rfl, criticalPaths_congr (hAdm t le_rfl)]
        exact hestimate G hfree d ((le_max_right _ _).trans hd) hdeg Good
          (fun u hu hlt ↦ hgood.cap u hu (by dsimp [t] at hlt; omega))

section Counting

variable {W : Type*} {G : SimpleGraph W}

private theorem path_three_parts {x : W} {pre mid post : List W} {n : ℕ}
    (h : PathFrom G x n (pre ++ mid ++ post)) :
    PathFrom G x pre.length pre ∧ PathFrom G (pre.getLastD x) mid.length mid ∧
      PathFrom G (mid.getLastD (pre.getLastD x)) post.length post := by
  have hlen : n = pre.length + (mid.length + post.length) := by
    simpa only [List.length_append, Nat.add_assoc] using h.length_eq.symm
  have h' : PathFrom G x (pre.length + (mid.length + post.length)) (pre ++ (mid ++ post)) := by
    rw [← hlen, ← List.append_assoc]
    exact h
  obtain ⟨hpre, hrest⟩ := PathFrom.append_parts (p := pre) (q := mid ++ post) rfl h'
  exact ⟨hpre, PathFrom.append_parts (p := mid) (q := post) rfl hrest⟩

private theorem last_append (x : W) (pre mid : List W) :
    (pre ++ mid).getLastD x = mid.getLastD (pre.getLastD x) := by
  cases e : mid.getLast? <;> simp [List.getLastD_eq_getLast?, List.getLast?_append, e]

private theorem reverse_cons_tail (x : W) (p : List W) :
    (x :: p).reverse = p.getLastD x :: (x :: p).reverse.tail := by
  have h : (x :: p).reverse.head? = some (p.getLastD x) := by
    rw [List.head?_reverse, List.getLast?_cons, List.getLastD_eq_getLast?]
  obtain ⟨q, hq⟩ := List.head?_eq_some_iff.mp h
  conv_rhs => rw [hq]
  simpa only [List.tail_cons] using hq

private theorem reverse_path {x : W} {p : List W} {n : ℕ} (h : PathFrom G x n p) :
    PathFrom G (p.getLastD x) n (x :: p).reverse.tail := by
  have he := reverse_cons_tail x p
  refine ⟨?_, ?_, ?_⟩
  · have hlen := congrArg List.length he
    simp only [List.length_reverse, List.length_cons, h.length_eq] at hlen
    omega
  · rw [← he]
    exact List.nodup_reverse.mpr h.nodup
  · rw [← he, List.isChain_reverse]
    exact h.chain.imp (fun {_ _} hadj ↦ G.adj_symm hadj)

variable [Fintype W]

private noncomputable def pathTails (G : SimpleGraph W) (x : W) (n : ℕ) : Finset (List W) :=
  (CriticalFamily.words n).filter (PathFrom G x n)

@[simp] private theorem mem_pathTails {p : List W} {x : W} {n : ℕ} :
    p ∈ pathTails G x n ↔ PathFrom G x n p := by
  simp only [pathTails, mem_filter, CriticalFamily.mem_words]
  exact ⟨And.right, fun hp ↦ ⟨hp.length_eq, hp⟩⟩

private noncomputable def rootedPaths (G : SimpleGraph W) (n : ℕ) (x : W) :
    Finset (W × List W) :=
  (pathTails G x n).map ⟨Prod.mk x, fun _ _ h ↦ congrArg Prod.snd h⟩

@[simp] private theorem mem_rootedPaths {p : W × List W} {x : W} {n : ℕ} :
    p ∈ rootedPaths G n x ↔ p.1 = x ∧ PathFrom G p.1 n p.2 := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_map.mp h
    exact ⟨rfl, mem_pathTails.mp hq⟩
  · rintro ⟨hx, hp⟩
    exact mem_map.mpr ⟨p.2, mem_pathTails.mpr (hx ▸ hp), Prod.ext hx.symm rfl⟩

private noncomputable def orderedPaths (G : SimpleGraph W) (n : ℕ) : Finset (W × List W) :=
  univ.biUnion (rootedPaths G n)

@[simp] private theorem mem_orderedPaths {p : W × List W} {n : ℕ} :
    p ∈ orderedPaths G n ↔ PathFrom G p.1 n p.2 := by
  simp [orderedPaths]

/-- All ordered length-`n` paths with the specified oriented segment at offset `a`. -/
private noncomputable def extensions (G : SimpleGraph W) (n a : ℕ)
    (q : W × List W) : Finset (W × List W) :=
  (orderedPaths G n).filter fun z ↦
    ∃ pre post : List W, pre.length = a ∧ pre.getLastD z.1 = q.1 ∧ z.2 = pre ++ q.2 ++ post

/-- A pinned extension injects into its backward prefix and forward suffix.
The product may also count incompatible choices, which is harmless. -/
private theorem card_extensions_le [DecidableRel G.Adj] {Δ n t a : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (q : W × List W) (hq : q.2.length = t) :
    (extensions G n a q).card ≤ Δ^(n-t) := by
  by_cases hvalid : a+t ≤ n
  · let A := pathTails G q.1 a
    let B := pathTails G (q.2.getLastD q.1) (n-a-t)
    let f (z : W × List W) := ((z.1 :: z.2.take a).reverse.tail, z.2.drop (a+t))
    have hdata (z : W × List W) (hz : z ∈ extensions G n a q) :
        (z.2.take a).getLastD z.1 = q.1 ∧
        z.2 = z.2.take a ++ q.2 ++ z.2.drop (a+t) ∧
        PathFrom G z.1 a (z.2.take a) ∧
        PathFrom G (q.2.getLastD q.1) (n-a-t) (z.2.drop (a+t)) := by
      obtain ⟨hz, pre, post, ha, hx, he⟩ := mem_filter.mp hz
      have hp := mem_orderedPaths.mp hz
      have hlen := hp.length_eq
      rw [he] at hp hlen
      simp only [List.length_append, ha, hq] at hlen
      have hpost : post.length = n-a-t := by omega
      have htake : z.2.take a = pre := by rw [he, ← ha, List.append_assoc, List.take_left]
      have hdrop : z.2.drop (a+t) = post := by
        rw [he, ← ha, ← hq, ← List.length_append, List.drop_left]
      obtain ⟨hp₁, _, hp₃⟩ := path_three_parts hp
      rw [htake, hdrop]
      exact ⟨hx, he, ha ▸ hp₁, hx ▸ hpost ▸ hp₃⟩
    have hcard : (extensions G n a q).card ≤ (A ×ˢ B).card := by
      apply card_le_card_of_injOn f
      · intro z hz
        obtain ⟨hx, _, hpre, hpost⟩ := hdata z hz
        refine mem_product.mpr ⟨mem_pathTails.mpr ?_, mem_pathTails.mpr hpost⟩
        exact hx ▸ reverse_path hpre
      · intro z hz w hw he
        obtain ⟨hx, hz', _, _⟩ := hdata z hz
        obtain ⟨hy, hw', _, _⟩ := hdata w hw
        have hrev : (z.1 :: z.2.take a).reverse = (w.1 :: w.2.take a).reverse := calc
          _ = q.1 :: (f z).1 := by conv_lhs => rw [reverse_cons_tail, hx]
          _ = q.1 :: (f w).1 := by rw [he]
          _ = _ := by conv_rhs => rw [reverse_cons_tail, hy]
        obtain ⟨hroot, hpre⟩ := List.cons.inj (List.reverse_inj.mp hrev)
        have hpost : z.2.drop (a+t) = w.2.drop (a+t) := congrArg Prod.snd he
        exact Prod.ext hroot (by rw [hz', hw', hpre, hpost])
    calc
      _ ≤ (A ×ˢ B).card := hcard
      _ ≤ Δ^a * Δ^(n-a-t) := by
        rw [card_product]
        exact Nat.mul_le_mul (PathFrom.card_le_pow hΔ a (fun _ hp ↦ mem_pathTails.mp hp))
          (PathFrom.card_le_pow hΔ (n-a-t) (fun _ hp ↦ mem_pathTails.mp hp))
      _ = Δ^(n-t) := by rw [← pow_add, show a+(n-a-t) = n-t by omega]
  · have hempty : extensions G n a q = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro z hz
      obtain ⟨hz, pre, post, ha, _, he⟩ := mem_filter.mp hz
      have hlen := (mem_orderedPaths.mp hz).length_eq
      rw [he] at hlen
      simp only [List.length_append, ha, hq] at hlen
      omega)
    simp [hempty]

/-- A shortest positive nongood segment is admissible, and it cannot be an edge. -/
private theorem exists_critical_subpath {Good : ℕ → W → List W → Prop} {cut : ℕ → ℕ}
    {d ε : ℝ} {L B : ℕ} (hgood : GoodLayers G d ε Good cut L B)
    {z : W × List W} (hz : z ∈ orderedPaths G (L+2)) (hnot : z ∉ cleanPaths G Good L) :
    ∃ t ∈ Icc 2 L, ∃ a ∈ range (L+3), ∃ q ∈ criticalPaths G Good t (cut t),
      z ∈ extensions G (L+2) a q := by
  have hpath := mem_orderedPaths.mp hz
  let bad (t : ℕ) : Prop := ∃ pre mid post : List W,
    z.2 = pre ++ mid ++ post ∧ mid.length = t ∧ 0 < t ∧ t ≤ L ∧
      ¬ Good t (pre.getLastD z.1) mid
  have hex : ∃ t, bad t := by
    have h : ¬ ∀ pre mid post : List W, z.2 = pre ++ mid ++ post →
        0 < mid.length → mid.length ≤ L → Good mid.length (pre.getLastD z.1) mid :=
      fun hc ↦ hnot (mem_cleanPaths.mpr ⟨hpath, hc⟩)
    push Not at h
    obtain ⟨pre, mid, post, he, hpos, hle, hm⟩ := h
    exact ⟨mid.length, pre, mid, post, he, rfl, hpos, hle, hm⟩
  let t := Nat.find hex
  obtain ⟨pre, mid, post, he, hmid, ht₀, htL, hn⟩ : bad t := Nat.find_spec hex
  have hp : PathFrom G (pre.getLastD z.1) t mid := by
    rw [he] at hpath
    exact hmid ▸ (path_three_parts hpath).2.1
  have ht₂ : 2 ≤ t := by
    by_contra! ht
    have ht' : t = 1 := by omega
    rw [ht'] at hp hn
    exact hn ((hgood.edge _ _).mpr hp)
  have hadm : CriticalFamily.Admissible G Good t (pre.getLastD z.1) mid := by
    refine ⟨hp, ?_⟩
    intro a b c habc hb₀ hbt
    by_contra hbad
    refine Nat.find_min hex hbt ⟨pre ++ a, b, c ++ post, ?_, rfl, hb₀, hbt.le.trans htL, ?_⟩
    · rw [he, habc]
      simp only [List.append_assoc]
    · simpa only [last_append] using hbad
  let q : W × List W := (pre.getLastD z.1, mid)
  have hlen := hpath.length_eq
  rw [he] at hlen
  simp only [List.length_append] at hlen
  refine ⟨t, mem_Icc.mpr ⟨ht₂, htL⟩, pre.length, mem_range.mpr (by omega), q, ?_, ?_⟩
  · exact mem_criticalPaths.mpr ⟨hadm,
      lt_of_not_ge (fun hcut ↦ hn ((hgood.light_iff t ht₂ htL _ _).mpr ⟨hadm, hcut⟩))⟩
  · exact mem_filter.mpr ⟨hz, pre, post, rfl, rfl, he⟩

/-- Sum over the critical length, offset, and oriented critical path. -/
private theorem card_nonclean_le [DecidableRel G.Adj] {d K ε : ℝ} {L B : ℕ}
    {Good : ℕ → W → List W → Prop} {cut : ℕ → ℕ}
    (hd : 0 ≤ d) (hK : 1 ≤ K) (hε : 0 ≤ ε) (hdeg : ∀ v, (G.degree v : ℝ) ≤ K*d)
    (hgood : GoodLayers G d ε Good cut L B) :
    (((orderedPaths G (L+2)) \ cleanPaths G Good L).card : ℝ) ≤
      ((L+3 : ℕ) : ℝ)^2 * ε * (Fintype.card W : ℝ) * (K*d)^(L+2) := by
  let Δ := ⌊K*d⌋₊
  have hΔ (v : W) : G.degree v ≤ Δ := Nat.le_floor (hdeg v)
  have hd' : d ≤ K*d := le_mul_of_one_le_left hd hK
  have hKd : 0 ≤ K*d := hd.trans hd'
  have hΔ' : (Δ : ℝ) ≤ K*d := Nat.floor_le hKd
  let n := L+2
  let T := Icc 2 L
  let I := range (L+3)
  let E (t a : ℕ) := (criticalPaths G Good t (cut t)).biUnion (extensions G n a)
  let C : ℝ := ε * (Fintype.card W : ℝ) * (K*d)^n
  have hεW : 0 ≤ ε * (Fintype.card W : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
  have hC : 0 ≤ C := mul_nonneg hεW (pow_nonneg hKd _)
  have hE (t : ℕ) (ht : t ∈ T) (a : ℕ) : ((E t a).card : ℝ) ≤ C := by
    obtain ⟨ht₂, htL⟩ := mem_Icc.mp ht
    have htn : t ≤ n := htL.trans (by dsimp [n]; omega)
    let Q := criticalPaths G Good t (cut t)
    have hnat : (E t a).card ≤ Q.card * Δ^(n-t) := calc
      _ ≤ ∑ q ∈ Q, (extensions G n a q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ Q, Δ^(n-t) := sum_le_sum fun q hq ↦
        card_extensions_le hΔ q (mem_criticalPaths.mp hq).1.1.length_eq
      _ = _ := by simp
    calc
      _ ≤ (Q.card : ℝ) * (Δ : ℝ)^(n-t) := by exact_mod_cast hnat
      _ ≤ ε * (Fintype.card W : ℝ) * (K*d)^t * (K*d)^(n-t) :=
        mul_le_mul ((hgood.sparse t ht₂ htL).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' _) hεW))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ' _) (pow_nonneg (Nat.cast_nonneg _) _)
          (mul_nonneg hεW (pow_nonneg hKd _))
      _ = C := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le htn]
  have hsub : orderedPaths G (L+2) \ cleanPaths G Good L ⊆ T.biUnion (fun t ↦ I.biUnion (E t)) := by
    intro z hz
    obtain ⟨hz, hz'⟩ := mem_sdiff.mp hz
    obtain ⟨t, ht, a, ha, q, hq, hext⟩ := exists_critical_subpath hgood hz hz'
    exact mem_biUnion.mpr ⟨t, ht, mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨q, hq, hext⟩⟩⟩
  have hT : (T.card : ℝ) ≤ ((L+3 : ℕ) : ℝ) := by
    exact_mod_cast (show T.card ≤ L+3 by
      rw [show T.card = L+1-2 from Nat.card_Icc 2 L]
      omega)
  calc
    _ ≤ ((T.biUnion (fun t ↦ I.biUnion (E t))).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ t ∈ T, ((I.biUnion (E t)).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := T) (t := fun t ↦ I.biUnion (E t)))
    _ ≤ ∑ t ∈ T, ∑ a ∈ I, ((E t a).card : ℝ) := sum_le_sum fun t _ ↦ by
      exact_mod_cast (card_biUnion_le (s := I) (t := E t))
    _ ≤ ∑ t ∈ T, ∑ _a ∈ I, C := sum_le_sum fun t ht ↦ sum_le_sum fun a _ ↦ hE t ht a
    _ = (T.card : ℝ) * ((L+3 : ℕ) : ℝ) * C := by simp [I, nsmul_eq_mul, mul_assoc]
    _ ≤ ((L+3 : ℕ) : ℝ)^2 * C := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)) hC
    _ = _ := by dsimp [C, n]; ring

private noncomputable def avoidingTails (G : SimpleGraph W) (x : W) (i : ℕ) (S : Finset W) :
    Finset (List W) :=
  (pathTails G x i).filter fun p ↦ ∀ v ∈ p, v ∉ S

@[simp] private theorem mem_avoidingTails {x : W} {p : List W} {i : ℕ} {S : Finset W} :
    p ∈ avoidingTails G x i S ↔ PathFrom G x i p ∧ ∀ v ∈ p, v ∉ S := by
  simp [avoidingTails]

/-- Growing an ordered simple path, with `S` containing vertices forbidden
in its tail. The quantity `S.card + i` bounds the budget of forbidden
vertices throughout the recursion. -/
private theorem card_avoidingTails_ge [DecidableRel G.Adj] {d : ℝ} {m : ℕ}
    (hdeg : ∀ x, d ≤ (G.degree x : ℝ)) (hd : 2 * (m : ℝ) ≤ d)
    (i : ℕ) (x : W) (S : Finset W) (hs : S.card + i ≤ m) :
    (d/2)^i ≤ ((avoidingTails G x i S).card : ℝ) := by
  have hd₂ : 0 ≤ d/2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  induction i generalizing x S with
  | zero =>
    have hcard : 1 ≤ (avoidingTails G x 0 S).card :=
      card_pos.mpr ⟨[], mem_avoidingTails.mpr ⟨PathFrom.nil G x, by simp⟩⟩
    rw [pow_zero]
    exact_mod_cast hcard
  | succ i ih =>
    let N := G.neighborFinset x \ S
    let B (y : W) := (avoidingTails G y i (insert x S)).map ⟨List.cons y, List.cons_injective⟩
    have hdis : (↑N : Set W).PairwiseDisjoint B := by
      intro y _ z _ hne
      apply Finset.disjoint_left.mpr
      intro p hp hp'
      obtain ⟨p, _, rfl⟩ := mem_map.mp hp
      obtain ⟨q, _, he⟩ := mem_map.mp hp'
      exact hne (List.cons.inj he).1.symm
    have hsub : N.biUnion B ⊆ avoidingTails G x (i+1) S := by
      intro p hp
      obtain ⟨y, hy, hm⟩ := mem_biUnion.mp hp
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hm
      obtain ⟨hyN, hyS⟩ := mem_sdiff.mp hy
      have hxy := (G.mem_neighborFinset x y).mp hyN
      obtain ⟨hq, havoid⟩ := mem_avoidingTails.mp hq
      refine mem_avoidingTails.mpr ⟨PathFrom.cons_iff.mpr ⟨hxy, ?_, hq⟩, ?_⟩
      · intro hx
        rcases List.mem_cons.mp hx with hx | hx
        · exact hxy.ne hx
        · exact havoid _ hx (mem_insert_self _ _)
      · intro v hv hvS
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hyS hvS
        · exact havoid _ hv (mem_insert_of_mem hvS)
    have hs' : (insert x S).card + i ≤ m := by have := card_insert_le x S; omega
    have hN : d/2 ≤ (N.card : ℝ) := by
      have hcard : G.degree x ≤ N.card + S.card := by
        rw [← G.card_neighborFinset_eq_degree]
        exact card_le_card_sdiff_add_card
      have hcast : (G.degree x : ℝ) ≤ (N.card : ℝ) + (S.card : ℝ) := by exact_mod_cast hcard
      have hS : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show S.card ≤ m by omega)
      linarith [hdeg x]
    calc
      _ = (d/2) * (d/2)^i := pow_succ' _ _
      _ ≤ (N.card : ℝ) * (d/2)^i := mul_le_mul_of_nonneg_right hN (pow_nonneg hd₂ _)
      _ = ∑ _y ∈ N, (d/2)^i := by simp [nsmul_eq_mul]
      _ ≤ ∑ y ∈ N, ((B y).card : ℝ) := sum_le_sum fun y _ ↦ by
        simpa only [B, card_map] using ih y (insert x S) hs'
      _ = ((N.biUnion B).card : ℝ) := by rw [card_biUnion hdis, Nat.cast_sum]
      _ ≤ _ := by exact_mod_cast card_le_card hsub

private theorem card_orderedPaths_ge [DecidableRel G.Adj] {d : ℝ} {n : ℕ}
    (hdeg : ∀ x, d ≤ (G.degree x : ℝ)) (hd : 2 * (n : ℝ) ≤ d) :
    (Fintype.card W : ℝ) * (d/2)^n ≤ ((orderedPaths G n).card : ℝ) := by
  have hdis : (↑(univ : Finset W) : Set W).PairwiseDisjoint (rootedPaths G n) := by
    intro x _ y _ hne
    apply Finset.disjoint_left.mpr
    intro p hx hy
    exact hne ((mem_rootedPaths.mp hx).1.symm.trans (mem_rootedPaths.mp hy).1)
  calc
    _ = ∑ _x : W, (d/2)^n := by simp [nsmul_eq_mul]
    _ ≤ ∑ x : W, ((rootedPaths G n x).card : ℝ) := sum_le_sum fun x _ ↦ by
      simpa [rootedPaths, avoidingTails] using card_avoidingTails_ge hdeg hd n x ∅ (by simp)
    _ = _ := by rw [orderedPaths, card_biUnion hdis, Nat.cast_sum]

end Counting

/-- A uniform critical estimate leaves a positive fraction (on the scale
`|V(G)| * d^(L+2)`) of ordered paths clean in the degree window. -/
theorem cleanMass_of_criticalEstimate {U : Type*} {H : SimpleGraph U} {L : ℕ} {K : ℝ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hcrit : CriticalEstimate H L K) : CleanMass H L K := by
  let n := L+2
  let c : ℝ := (1/2)^n / 2
  let M : ℝ := ((L+3 : ℕ) : ℝ)^2 * K^n
  let ε := c / M
  have hc : 0 < c := by dsimp [c]; positivity
  have hM : 0 < M := by
    have hK₀ : 0 < K := zero_lt_one.trans_le hK
    dsimp [M]
    positivity
  have hε : 0 < ε := div_pos hc hM
  have hL' : L-1+1 = L := by omega
  obtain ⟨cut, B, D, hB, hD, hlayers⟩ := exists_goodLayers hcrit hε (L-1) hL'.le
  refine ⟨B, max D (2 * (n : ℝ)), c, hB, hD.trans_le (le_max_left _ _), hc, ?_⟩
  intro W _ _ G _ hfree d hd hdegree
  have hDd : D ≤ d := (le_max_left _ _).trans hd
  have hd₀ : 0 ≤ d := (hD.trans_le hDd).le
  obtain ⟨Good, hgood⟩ := hlayers G hfree d hDd (fun v ↦ (hdegree v).2)
  rw [hL'] at hgood
  refine ⟨Good, hgood.cap, ?_⟩
  have hclean_sub : cleanPaths G Good L ⊆ orderedPaths G n := fun _ hp ↦
    mem_orderedPaths.mpr (mem_cleanPaths.mp hp).1
  have htotal := card_orderedPaths_ge (fun v ↦ (hdegree v).1)
    ((le_max_right D (2 * (n : ℝ))).trans hd)
  have hremove := card_nonclean_le hd₀ hK hε.le (fun v ↦ (hdegree v).2) hgood
  have hremEq : ((L+3 : ℕ) : ℝ)^2 * ε * (Fintype.card W : ℝ) * (K*d)^n =
      c * (Fintype.card W : ℝ) * d^n := calc
    _ = M * ε * (Fintype.card W : ℝ) * d^n := by dsimp only [M]; rw [mul_pow]; ring
    _ = _ := by rw [show M * ε = c from mul_div_cancel₀ _ hM.ne']
  have htEq : (Fintype.card W : ℝ) * (d/2)^n = 2 * (c * (Fintype.card W : ℝ) * d^n) := by
    dsimp only [c]
    rw [show d / 2 = (1/2 : ℝ) * d by ring, mul_pow]
    ring
  have hpart : (((orderedPaths G n \ cleanPaths G Good L).card : ℝ) +
      ((cleanPaths G Good L).card : ℝ)) = ((orderedPaths G n).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hclean_sub
  change c * (Fintype.card W : ℝ) * d^n ≤ _
  change _ ≤ ((L+3 : ℕ) : ℝ)^2 * ε * (Fintype.card W : ℝ) * (K*d)^n at hremove
  rw [htEq] at htotal
  rw [hremEq] at hremove
  linarith only [htotal, hremove, hpart]

end Apex
