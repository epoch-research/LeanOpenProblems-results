import Submission.LightLayoutThinning

/-!
# Packing clean connectors

Fixing the two caps costs at most `N²`. Once these caps are fixed, the middle
segment determines the route. Splitting at any connector-interior vertex gives
two short segments with both pairs of endpoints fixed.
-/

namespace E571.LightLayoutAux

open Route Finset

variable {W : Type} {k n : ℕ}

/-- The part from the first core vertex to the second, inclusive. -/
def body (r : Route W (k+3)) : Route W (k+1) := fun i => r i.succ.castSucc

abbrev coreL (r : Route W (k+3)) := (body r).start
abbrev coreR (r : Route W (k+3)) := (body r).finish
abbrev innerAt (i : Fin k) (r : Route W (k+3)) := body r i.castSucc.succ

private theorem body_eq_seg (r : Route W (k+3)) : body r = r.seg 1 (k+1) (by omega) := by
  funext i
  apply congrArg r
  exact Fin.ext (Nat.add_comm ..)

private theorem ext_body {r s : Route W (k+3)} (hu : r.start = s.start) (hv : r.finish = s.finish)
    (he : body r = body s) : r = s := by
  funext i
  exact Fin.lastCases hv (fun b => Fin.cases hu (fun t => congrFun he t) b) i

/-- All different levels are disjoint, including the two caps and the two core levels.
At each connector-interior level, different routes also use different vertices. -/
structure Packed (G : SimpleGraph W) (k : ℕ) (T : Finset (Route W (k+3))) where
  u : W
  v : W
  level : W → ℕ
  path : ∀ r ∈ T, Path G r
  caps : ∀ r ∈ T, r.start = u ∧ r.finish = v
  levels : ∀ r ∈ T, ∀ i, level (r i) = i.val
  pairs : Set.InjOn (fun r : Route W (k+3) => (coreL r, coreR r)) T
  inner : ∀ i : Fin k, Set.InjOn (innerAt (W := W) i) T

variable [Fintype W]

open scoped Classical in
abbrev ShortBound (A : Finset (Route W (k+3))) (L : ℕ) : Prop :=
  ∀ (a i : ℕ) (hai : a+i ≤ k+3), 0 < i → i ≤ k+1 → ∀ u v : W,
    (between (A.image (fun r => r.seg a i hai)) u v).card ≤ L

omit [Fintype W] in
private theorem mem_between {S : Finset (Route W n)} {u v : W} {r : Route W n} :
    r ∈ between S u v ↔ r ∈ S ∧ r.start = u ∧ r.finish = v := by simp [between]

private theorem common_caps [Nonempty W] (A : Finset (Route W n)) : ∃ u v : W,
    A.card ≤ (Fintype.card W * Fintype.card W) * (between A u v).card := by
  classical
  let f (r : Route W n) := (r.start, r.finish)
  obtain ⟨z, _, hz⟩ := exists_max_image (univ : Finset (W × W))
    (fun z => (A.filter (fun r => f r = z)).card) univ_nonempty
  have hc := card_le_mul_card_image_of_maps_to (f := f) (s := A) (fun _ _ => mem_univ _)
    _ hz
  refine ⟨z.1, z.2, ?_⟩
  obtain ⟨u,v⟩ := z
  simpa [f, between, mul_comm] using hc

omit [Fintype W] in
open scoped Classical in
private theorem pair_count {A S : Finset (Route W (k+3))} {L : ℕ} (hB : ShortBound A L)
    {u v : W} (hS : S ⊆ between A u v) (z : W × W) :
    (S.filter (fun r => (coreL r, coreR r) = z)).card ≤ L := by
  classical
  let M := between (A.image body) z.1 z.2
  have hb : (body : Route W (k+3) → _) = fun r => r.seg 1 (k+1) (by omega) := funext body_eq_seg
  have hM : M.card ≤ L := by
    simpa only [M, hb] using hB 1 (k+1) (by omega) (by omega) le_rfl z.1 z.2
  refine le_trans (card_le_card_of_injOn (t := M) body ?_ ?_) hM
  · intro r hr
    obtain ⟨hr, he⟩ := mem_filter.mp hr
    exact mem_between.mpr ⟨mem_image_of_mem _ (mem_between.mp (hS hr)).1,
      congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro r hr s hs he
    obtain ⟨_, hu, hv⟩ := mem_between.mp (hS (mem_filter.mp hr).1)
    obtain ⟨_, hu', hv'⟩ := mem_between.mp (hS (mem_filter.mp hs).1)
    exact ext_body (hu.trans hu'.symm) (hv.trans hv'.symm) he

omit [Fintype W] in
private theorem seg_at (r : Route W n) (a j : ℕ) (ha : a+j ≤ n) (i : Fin (j+1))
    (b : Fin (n+1)) (h : a+i.val = b.val) : r.seg a j ha i = r b := congrArg r (Fin.ext h)

omit [Fintype W] in
private theorem split_inj (m : ℕ) (hm : m ≤ n) : Function.Injective (fun r : Route W n =>
    (r.seg 0 m (by omega), r.seg m (n-m) (by omega))) := by
  intro r s he
  funext i
  by_cases hi : i.val ≤ m
  · let b : Fin (m+1) := ⟨i.val, by omega⟩
    have ha : 0+b.val = i.val := Nat.zero_add _
    exact (seg_at r _ _ (by omega) b i ha).symm.trans ((congrFun (congrArg Prod.fst he) b).trans
      (seg_at s _ _ (by omega) b i ha))
  · let b : Fin (n-m+1) := ⟨i.val-m, by omega⟩
    have ha : m+b.val = i.val := by dsimp [b]; omega
    exact (seg_at r _ _ (by omega) b i ha).symm.trans ((congrFun (congrArg Prod.snd he) b).trans
      (seg_at s _ _ (by omega) b i ha))

omit [Fintype W] in
open scoped Classical in
private theorem inner_count {A S : Finset (Route W (k+3))} {L : ℕ} (hB : ShortBound A L)
    {u v : W} (hS : S ⊆ between A u v) (i : Fin k) (w : W) :
    (S.filter (fun r => innerAt i r = w)).card ≤ L*L := by
  classical
  let t := i.castSucc.succ.succ.castSucc
  let m := i.val+2
  have hm : 2 ≤ m ∧ m ≤ k+1 := by dsimp [m]; omega
  let p (r : Route W (k+3)) := r.seg 0 m (by omega)
  let q (r : Route W (k+3)) := r.seg m (k+3-m) (by omega)
  let X := between (A.image p) u w
  let Y := between (A.image q) w v
  have hX : X.card ≤ L := hB 0 m (by omega) (by omega) hm.2 u w
  have hY : Y.card ≤ L := hB m (k+3-m) (by omega) (by omega) (by omega) w v
  calc
    _ ≤ (X ×ˢ Y).card := by
      apply card_le_card_of_injOn (fun r => (p r, q r)) _ (split_inj m (by omega)).injOn
      intro r hr
      obtain ⟨hr, hw⟩ := mem_filter.mp hr
      obtain ⟨ha, hu, hv⟩ := mem_between.mp (hS hr)
      apply mem_product.mpr
      constructor
      · exact mem_between.mpr ⟨mem_image_of_mem _ ha, (seg_at r 0 m (by omega) 0 0 rfl).trans hu,
          (seg_at r 0 m (by omega) (Fin.last m) t (Nat.zero_add _)).trans hw⟩
      · exact mem_between.mpr ⟨mem_image_of_mem _ ha, (seg_at r m (k+3-m) (by omega) 0 t rfl).trans hw,
          (seg_at r m (k+3-m) (by omega) (Fin.last _) (Fin.last _) (by simp; omega)).trans hv⟩
    _ = X.card * Y.card := card_product ..
    _ ≤ L * L := Nat.mul_le_mul hX hY

/-- Uniform total loss, not including the factor of `N` after cancellation. -/
def packingLoss (k U L : ℕ) := U * (k+2)^(k+2) * L * (L*L)^k

/-- The quantitative packing lemma, valid also for `k = 0` (no interior levels). -/
theorem large_packed [Nonempty W] {G : SimpleGraph W} {D U L : ℕ} {A : Finset (Route W (k+3))}
    (hA : A ⊆ paths G (k+3)) (hsize : Fintype.card W * D^(k+3) ≤ U * A.card)
    (hB : ShortBound A L) : ∃ (T : Finset (Route W (k+3))) (_ : Packed G k T),
      D^(k+3) ≤ packingLoss k U L * Fintype.card W * T.card := by
  classical
  let N := Fintype.card W
  obtain ⟨u, v, hcap⟩ := common_caps A
  let P := between A u v
  have hp {r} (hr : r ∈ P) : Path G r := mem_paths.mp (hA (mem_between.mp hr).1)
  obtain ⟨c, S, hSP, hcol, hc⟩ := color_code P body (fun r hr =>
    (hp hr).2.comp (fun _ _ e => Fin.succ_inj.mp (Fin.castSucc_inj.mp e)))
  simp only [Fintype.card_fin] at hcol
  obtain ⟨Q, hQS, hpair, hQ⟩ := thin_one S (fun r => (coreL r, coreR r)) (B := L) (fun z => by
    have h := pair_count hB hSP z
    convert h using 1
    congr 1
    ext r; simp)
  obtain ⟨T, hTQ, hthin, hT⟩ := thin_many Q innerAt (B := L*L) (inner_count hB (hQS.trans hSP)) univ
  simp only [card_univ, Fintype.card_fin] at hthin
  have hTS := hTQ.trans hQS
  have hTP := hTS.trans hSP
  let lev (w : W) : ℕ := if w = u then 0 else if w = v then k+3 else (c w).val+1
  refine ⟨T, ⟨u, v, lev, fun _ h => hp (hTP h), fun _ h => (mem_between.mp (hTP h)).2, ?_,
    hQ.mono hTQ, fun i => hT i (mem_univ _)⟩, ?_⟩
  · intro r hr i
    have hrp := hp (hTP hr)
    obtain ⟨_, hu, hv⟩ := mem_between.mp (hTP hr)
    have huv : v ≠ u := by
      rw [← hu, ← hv]
      exact hrp.2.ne (by intro he; have := congrArg Fin.val he; simp at this)
    refine Fin.lastCases ?_ (fun b => ?_) i
    · change lev r.finish = k+3
      simp [lev, hv, huv]
    · refine Fin.cases ?_ (fun j => ?_) b
      · change lev r.start = 0
        simp [lev, hu]
      · change lev (body r j) = j.val+1
        have hju : body r j ≠ u := by
          rw [← hu]; apply hrp.2.ne; exact fun he => by simpa using congrArg Fin.val he
        have hjv : body r j ≠ v := by
          rw [← hv]; apply hrp.2.ne; intro he; have hh := congrArg Fin.val he
          simp at hh; omega
        simp [lev, hju, hjv, hc r (hTS hr) j]
  · apply Nat.le_of_mul_le_mul_left (c := N) _ Fintype.card_pos
    calc
      N * D^(k+3) ≤ U * A.card := hsize
      _ ≤ U * (N*N * P.card) := Nat.mul_le_mul_left _ hcap
      _ ≤ U * (N*N * ((k+2)^(k+2) * (L * ((L*L)^k * T.card)))) := by
        gcongr
        exact hcol.trans (Nat.mul_le_mul_left _ (hpair.trans (Nat.mul_le_mul_left _ hthin)))
      _ = N * (packingLoss k U L * N * T.card) := by unfold packingLoss; ac_rfl

end E571.LightLayoutAux
