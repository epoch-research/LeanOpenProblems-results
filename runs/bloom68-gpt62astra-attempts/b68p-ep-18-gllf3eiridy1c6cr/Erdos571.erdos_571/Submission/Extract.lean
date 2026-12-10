import Submission.CleanPaths
import Submission.ExtractBounds
import Submission.ExtractCounting

/-!
# Extracting a frame from clean paths

Assign vertices their roles by finite averaging, then fix the two anchors. For
these paths the bounded short subwords control the entire conflict neighborhood.
Packing paths outside one another's conflict neighborhoods gives private route
interiors and distinct branch edges. All estimates below are over the naturals.
-/

namespace E571
open Finset SimpleGraph
open scoped Classical

namespace ExtractTools

/-- With roles separated and conflicts removed, the middle paths are routes in
a frame. The branch sets can include all neighbors having the appropriate role. -/
private theorem frame_of_packing {V : Type} [Fintype V] (G : SimpleGraph V) {k Δ : ℕ}
    (hk : 0 < k) (hdeg : ∀ x, G.degree x ≤ Δ) (P : Finset (Word V (k+2)))
    (hne : P.Nonempty) (hw : ∀ p ∈ P, WalkWord G p) {a b : V}
    (ha : ∀ p ∈ P, p 0 = a) (hb : ∀ p ∈ P, p (Fin.last (k+2)) = b)
    (col : V → ℕ) (hc : ∀ p ∈ P, ∀ i, col (p i) = i.val)
    (hpack : ∀ p ∈ P, ∀ q ∈ P, Conflict p q → p = q) :
    ∃ F : Frame G k, F.left.card + F.right.card ≤ 2*Δ ∧ F.edges.card = P.card := by
  let L := (G.neighborFinset a).filter (fun v => col v = 1)
  let R := (G.neighborFinset b).filter (fun v => col v = k+1)
  let E := P.image branches
  obtain ⟨p₀, hp₀⟩ := hne
  have ca : col a = 0 := by rw [← ha p₀ hp₀]; exact hc p₀ hp₀ 0
  have cb : col b = k+2 := by rw [← hb p₀ hp₀]; exact hc p₀ hp₀ (Fin.last (k+2))
  have cL {v : V} (h : v ∈ L) : col v = 1 := (mem_filter.mp h).2
  have cR {v : V} (h : v ∈ R) : col v = k+1 := (mem_filter.mp h).2
  have cLR {v : V} (h : v ∈ L ∪ R) : col v = 1 ∨ col v = k+1 := (mem_union.mp h).imp cL cR
  have cm (p : Word V (k+2)) (hp : p ∈ P) (i : Fin (k+1)) :
      col (p (midPos i)) = i.val+1 := hc p hp (midPos i)
  have ends (p : Word V (k+2)) (hp : p ∈ P) : (branches p).1 ∈ L ∧ (branches p).2 ∈ R := by
    have hl : G.Adj a (p (midPos (0 : Fin (k+1)))) := by rw [← ha p hp]; exact hw p hp 0
    have hr : G.Adj b (p (midPos (Fin.last k))) := by
      rw [← hb p hp]; exact (hw p hp (Fin.last (k+1))).symm
    exact ⟨mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hl, cm p hp 0⟩,
      mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hr, cm p hp (Fin.last k)⟩⟩
  have hrep (e : ↥E) : ∃ p ∈ P, branches p = e.val := mem_image.mp e.prop
  choose rep hmem hpair using hrep
  let route (e : ↥E) (i : Fin (k+1)) := rep e (midPos i)
  have cr (e : ↥E) (i : Fin (k+1)) : col (route e i) = i.val+1 := cm (rep e) (hmem e) i
  let F : Frame G k := {
    left := L, right := R, a := a, b := b
    ab := by intro he; rw [he] at ca; omega
    disj := disjoint_left.mpr (by intro v hl hr; have := cL hl; have := cR hr; omega)
    aout := by intro h; have := cLR h; omega
    bout := by intro h; have := cLR h; omega
    starL := fun x hx => (G.mem_neighborFinset ..).mp (mem_filter.mp hx).1
    starR := fun y hy => (G.mem_neighborFinset ..).mp (mem_filter.mp hy).1
    edges := E
    ends := by intro e he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact ends p hp
    route := route
    walk := fun e i => hw (rep e) (hmem e) i.succ.castSucc
    start := fun e => congrArg Prod.fst (hpair e)
    stop := fun e => congrArg Prod.snd (hpair e)
    outside := by
      intro e i hi hi' h
      have hval := cr e i
      rcases mem_insert.mp h with he | h
      · rw [he, ca] at hval; omega
      rcases mem_insert.mp h with he | h
      · rw [he, cb] at hval; omega
      have := cLR h; omega
    distinct := by
      intro e f i j hi hi' hj hj' heq
      have hij : i = j := Fin.ext (Nat.add_right_cancel
        ((cr e i).symm.trans ((congrArg col heq).trans (cr f j))))
      subst j
      have h := hpack (rep e) (hmem e) (rep f) (hmem f) (Or.inr ⟨i, hi, hi', heq⟩)
      exact ⟨Subtype.ext ((hpair e).symm.trans ((congrArg branches h).trans (hpair f))), rfl⟩ }
  have hL : L.card ≤ Δ := (card_filter_le ..).trans (hdeg a)
  have hR : R.card ≤ Δ := (card_filter_le ..).trans (hdeg b)
  exact ⟨F, by change L.card + R.card ≤ 2*Δ; omega,
    card_image_of_injOn (fun p hp q hq he => hpack p hp q hq (Or.inl he))⟩

/-- Reciprocal density loss, not including the choice of two anchors. -/
def extractCost (k D : ℕ) : ℕ := (k+3)^(k+3) * packCost k D

/-- Extraction from any nonempty clean family, independent of how it was obtained. -/
theorem frame_of_clean_family {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k D Δ : ℕ} (hk : 0 < k) (hdeg : ∀ x, G.degree x ≤ Δ)
    (A : Finset (Word V (k+2))) (hne : A.Nonempty)
    (hs : ∀ p ∈ A, WalkWord G p ∧ Function.Injective p) (hD : PieceBound A D) :
    ∃ F : Frame G k, F.left.card + F.right.card ≤ 2*Δ ∧
      A.card ≤ extractCost k D * (Fintype.card V)^2 * F.edges.card := by
  obtain ⟨c, hcolors⟩ := choose_colors A fun p hp => (hs p hp).2
  let T := A.filter fun p => ∀ i, c (p i) = i
  have hT : A.card ≤ (k+3)^(k+3) * T.card := by
    simp only [Fintype.card_fin] at hcolors
    unfold T; convert! hcolors using 1; congr!
  let anchors (p : Word V (k+2)) := (p 0, p (Fin.last (k+2)))
  obtain ⟨xy, hxy⟩ := choose_fiber T anchors
  let B := T.filter fun p => anchors p = xy
  have hB : T.card ≤ (Fintype.card V)^2 * B.card := by
    simp only [Fintype.card_prod] at hxy
    unfold B; rw [pow_two]; convert! hxy using 1; congr!
  have hBT : B ⊆ T := filter_subset ..
  have hBA : B ⊆ A := hBT.trans (filter_subset ..)
  have ha (p : Word V (k+2)) (hp : p ∈ B) : p 0 = xy.1 := congrArg Prod.fst (mem_filter.mp hp).2
  have hb (p : Word V (k+2)) (hp : p ∈ B) : p (Fin.last (k+2)) = xy.2 := congrArg Prod.snd (mem_filter.mp hp).2
  obtain ⟨P, hPB, hpack, hP⟩ := pack B Conflict (fun _ => Or.inl rfl) conflict_symm
    (fun p _ => conflict_bound hD hBA ha hb hk p)
  have hm : A.card ≤ extractCost k D * (Fintype.card V)^2 * P.card := calc
    _ ≤ (k+3)^(k+3) * T.card := hT
    _ ≤ (k+3)^(k+3) * ((Fintype.card V)^2 * B.card) := Nat.mul_le_mul_left _ hB
    _ ≤ (k+3)^(k+3) * ((Fintype.card V)^2 * (packCost k D * P.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP)
    _ = _ := by unfold extractCost; ac_rfl
  have hneP : P.Nonempty := by
    by_contra! h; rw [h, card_empty, Nat.mul_zero] at hm; exact (card_pos.mpr hne).not_ge hm
  obtain ⟨F, hsize, hcard⟩ := frame_of_packing G hk hdeg P hneP
    (fun p hp => (hs p (hBA (hPB hp))).1) (fun p hp => ha p (hPB hp)) (fun p hp => hb p (hPB hp))
    (fun v => (c v).val) (fun p hp i => congrArg Fin.val ((mem_filter.mp (hBT (hPB hp))).2 i)) hpack
  exact ⟨F, hsize, hcard ▸ hm⟩

end ExtractTools

/-- An almost-regular nonempty host without a full frame has a frame with
`O(K*d)` branch vertices and `Ω(d^(k+2)/|V|)` distinct routed branch edges. -/
theorem clean_frame {k t K : ℕ} (hk : 0 < k) (ht : 0 < t) (hK : 0 < K) :
    ∃ C d0 : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (d : ℕ),
      d0 ≤ d → (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → ¬Full G k t →
      ∃ F : Frame G k, F.left.card + F.right.card ≤ 2*(K*d) ∧
        d^(k+2) ≤ C * Fintype.card V * F.edges.card := by
  obtain ⟨D, C, d₁, hC, hclean⟩ := clean_paths hk ht hK
  refine ⟨C * ExtractTools.extractCost k D, max d₁ 1, ?_, ?_⟩
  · unfold ExtractTools.extractCost ExtractTools.packCost; positivity
  intro V _ _ G d hd hreg hfree
  obtain ⟨hd₁, hpos⟩ := max_le_iff.mp hd
  obtain ⟨A, hs, hmass, hD⟩ := hclean G d hd₁ hreg hfree
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hne : A.Nonempty := by
    by_contra! h; rw [h, card_empty, Nat.mul_zero] at hmass
    exact (Nat.mul_pos hn (pow_pos (by omega : 0 < d) _)).not_ge hmass
  obtain ⟨F, hsize, hcard⟩ := ExtractTools.frame_of_clean_family G hk (fun x => (hreg x).2) A hne hs hD
  refine ⟨F, hsize, Nat.le_of_mul_le_mul_left (c := Fintype.card V) ?_ hn⟩
  calc
    _ ≤ C * A.card := hmass
    _ ≤ C * (ExtractTools.extractCost k D * (Fintype.card V)^2 * F.edges.card) := Nat.mul_le_mul_left _ hcard
    _ = _ := by rw [pow_two]; ac_rfl

end E571
