import Submission.Apex
import Submission.PathWords

/-! # Greedy routing for a subdivided bipartite pattern with two apices

Only the chosen old vertices, the two apex images, and previously chosen
interiors are forbidden when selecting the route of the next edge. Thus the
forbidden-set bound is independent of the host and of the sizes of the pools.
-/

namespace Erdos571.Routing
open Function SimpleGraph Finset

variable {V E T : Type*} [Fintype V] [Fintype E] {G : SimpleGraph T}

/-- A uniform budget for previously named vertices; `k` counts the interiors
of an edge route, not its steps. -/
def apexCap (_L : Apex.Pattern V E) (k : ℕ) : ℕ :=
  2 + Fintype.card V + (k + 1) * Fintype.card E

omit [Fintype E] in
/-- Assign the two apices and the old vertices before selecting interiors. -/
private theorem placeBase (L : Apex.Pattern V E) (w v : T) (Z Y : Finset T)
    (hwv : w ≠ v) (hwY : w ∉ Y) (hvZ : v ∉ Z) (hZY : Disjoint Z Y)
    (hZ : Fintype.card V ≤ Z.card) (hY : Fintype.card V ≤ Y.card)
    (hw : ∀ z ∈ Z, G.Adj w z) (hv : ∀ y ∈ Y, G.Adj v y) :
    ∃ (a : Fin 2 → T) (f : V → T), Injective (Sum.elim a f) ∧
      (∀ z, G.Adj (a (L.cool z)) (f z)) ∧
      ∀ e, f (L.left e) ∈ Z ∧ f (L.right e) ∈ Y := by
  classical
  obtain ⟨row : V ↪ Z⟩ := (Embedding.nonempty_iff_card_le (α := V) (β := ↥Z)).mpr (by simpa using hZ)
  obtain ⟨col : V ↪ Y⟩ := (Embedding.nonempty_iff_card_le (α := V) (β := ↥Y)).mpr (by simpa using hY)
  let a : Fin 2 → T := fun c ↦ if c = 0 then w else v
  let f : V → T := fun t ↦ if L.cool t = 0 then (row t).val else (col t).val
  have apart (i j : V) : (row i).val ≠ (col j).val := fun h ↦
    disjoint_left.mp hZY (row i).property (h ▸ (col j).property)
  refine ⟨a, f, Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [a]
  · intro i j h
    by_cases hi : L.cool i = 0 <;> by_cases hj : L.cool j = 0 <;> simp only [f, hi, hj, ↓reduceIte] at h
    · exact row.injective (Subtype.ext h)
    · exact (apart i j h).elim
    · exact (apart j i h.symm).elim
    · exact col.injective (Subtype.ext h)
  · intro c i
    by_cases hc : c = 0 <;> by_cases hi : L.cool i = 0 <;> simp only [a, f, hc, hi, ↓reduceIte]
    · exact (hw _ (row i).property).ne
    · exact fun h ↦ hwY (h ▸ (col i).property)
    · exact fun h ↦ hvZ (h ▸ (row i).property)
    · exact (hv _ (col i).property).ne
  · intro i
    by_cases hi : L.cool i = 0
    · simpa [a, f, hi] using hw _ (row i).property
    · simpa [a, f, hi] using hv _ (col i).property
  · intro e
    simp only [f, L.hl, L.hr, Fin.zero_ne_one.symm, ↓reduceIte]
    exact ⟨(row _).property, (col _).property⟩

/-- Pack fixed-size ordered blocks edge by edge. Each new block avoids the
image of the old blocks as well as the designated base vertices. -/
private theorem chooseBlocks (k : ℕ) (w : T) (base : Finset T)
    (P : E → (Fin k → T) → Prop)
    (supply : ∀ (e : E) (W : Finset T), base ⊆ W → W.card ≤ base.card + Fintype.card E * k →
      ∃ b : Fin k → T, P e b ∧ Injective b ∧ ∀ i, b i ∉ W) :
    ∃ m : E × Fin k → T, (∀ e, P e (fun i ↦ m (e, i))) ∧
      Injective m ∧ ∀ u, m u ∉ base := by
  classical
  have pack (s : Finset E) : ∃ m : E × Fin k → T,
      (∀ e ∈ s, P e (fun i ↦ m (e, i))) ∧
      (∀ u : E × Fin k, u.1 ∈ s → m u ∉ base) ∧
      ∀ u v : E × Fin k, u.1 ∈ s → v.1 ∈ s → m u = m v → u = v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ w, by simp⟩
    | @insert e s he ih =>
      obtain ⟨m, hm, hbase, hinj⟩ := ih
      let old := s ×ˢ (univ : Finset (Fin k))
      let W := base ∪ old.image m
      have hW : W.card ≤ base.card + Fintype.card E * k := calc
        W.card ≤ base.card + (old.image m).card := card_union_le ..
        _ ≤ base.card + old.card := Nat.add_le_add_left card_image_le _
        _ ≤ base.card + Fintype.card E * k := by
          simp only [old, card_product, card_univ, Fintype.card_fin]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right k (card_le_univ s)) _
      have baseW : base ⊆ W := subset_union_left
      have oldW (u : E × Fin k) (hu : u.1 ∈ s) : m u ∈ W :=
        mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨hu, mem_univ _⟩))
      obtain ⟨b, hb, hbi, hbW⟩ := supply e W baseW hW
      let m' : E × Fin k → T := fun u ↦ if u.1 = e then b u.2 else m u
      refine ⟨m', ?_, ?_, ?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · simpa [m'] using hb
        · have hqe : q ≠ e := fun h ↦ he (h ▸ hq)
          simpa [m', hqe] using hm q hq
      · intro u hu
        by_cases h : u.1 = e
        · simpa [m', h] using fun hx ↦ hbW u.2 (baseW hx)
        · simpa [m', h] using hbase u ((mem_insert.mp hu).resolve_left h)
      · intro u v hu hv h
        by_cases hu' : u.1 = e <;> by_cases hv' : v.1 = e <;> simp only [m', hu', hv', ↓reduceIte] at h
        · exact Prod.ext (hu'.trans hv'.symm) (hbi h)
        · exact (hbW u.2 (h ▸ oldW v ((mem_insert.mp hv).resolve_left hv'))).elim
        · exact (hbW v.2 (h ▸ oldW u ((mem_insert.mp hu).resolve_left hu'))).elim
        · exact hinj u v ((mem_insert.mp hu).resolve_left hu') ((mem_insert.mp hv).resolve_left hv') h
  obtain ⟨m, hP, hbase, hinj⟩ := pack univ
  exact ⟨m, fun e ↦ hP e (mem_univ _), fun {_ _} ↦ hinj _ _ (mem_univ _) (mem_univ _),
    fun u ↦ hbase u (mem_univ _)⟩

/-- Rebuild a word from its endpoints and its ordered block of interiors. -/
private abbrev fill {k : ℕ} (z y : T) (b : Fin k → T) : Word T (k + 1) :=
  Fin.cons z (Fin.snoc b y)

private theorem block_of_fresh {k : ℕ} {z y : T} {W : Finset T}
    (h : Fresh G (k + 1) z y W) : ∃ b : Fin k → T,
      (∀ j : Fin (k + 1), G.Adj (fill z y b j.castSucc) (fill z y b j.succ)) ∧
      Injective b ∧ ∀ i, b i ∉ W := by
  obtain ⟨p, hp, he, hW⟩ := h
  let b := fun i : Fin k ↦ p i.castSucc.succ
  have hf : fill z y b = p := by
    funext j
    induction j using Fin.cases with
    | zero => exact (congrArg Prod.fst he).symm
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        simp only [fill, Fin.cons_succ, Fin.snoc_last]
        exact (congrArg Prod.snd he).symm
      | cast i => simp [fill, b]
  refine ⟨b, by rw [hf]; exact hp.2,
    (hp.1.comp (Fin.succ_injective _)).comp (Fin.castSucc_injective _), ?_⟩
  intro i hi
  exact hW _ hi ⟨i.castSucc.succ, by simp, by simp, rfl⟩

/-- The common routing argument only calls the supplier on sets that already
contain the starting vertex. The odd branch can thus prepend its edge without
enlarging the forbidden set. -/
private theorem contained_of_supply (L : Apex.Pattern V E) (k : ℕ) (w v : T) (Z Y : Finset T)
    (hwv : w ≠ v) (hwY : w ∉ Y) (hvZ : v ∉ Z) (hZY : Disjoint Z Y)
    (hZ : Fintype.card V ≤ Z.card) (hY : Fintype.card V ≤ Y.card)
    (hw : ∀ z ∈ Z, G.Adj w z) (hv : ∀ y ∈ Y, G.Adj v y)
    (hr : ∀ z ∈ Z, ∀ y ∈ Y, ∀ W : Finset T, z ∈ W → W.card ≤ apexCap L k →
      Fresh G (k+1) z y W) : L.subGraph k ⊑ G := by
  classical
  obtain ⟨a, f, haf, hspoke, hsides⟩ := placeBase L w v Z Y hwv hwY hvZ hZY hZ hY hw hv
  let base := (univ : Finset (Fin 2 ⊕ V)).image (Sum.elim a f)
  have memBase (u : Fin 2 ⊕ V) : Sum.elim a f u ∈ base := mem_image_of_mem _ (mem_univ _)
  have cb : base.card ≤ 2 + Fintype.card V := by
    simpa only [card_univ, Fintype.card_sum, Fintype.card_fin] using
      (card_image_le (s := (univ : Finset (Fin 2 ⊕ V))) (f := Sum.elim a f))
  let P (e : E) (b : Fin k → T) := ∀ j : Fin (k + 1),
    G.Adj (fill (f (L.left e)) (f (L.right e)) b j.castSucc)
          (fill (f (L.left e)) (f (L.right e)) b j.succ)
  have supply (e : E) (W : Finset T) (hsub : base ⊆ W)
      (hsize : W.card ≤ base.card + Fintype.card E * k) :
      ∃ b : Fin k → T, P e b ∧ Injective b ∧ ∀ i, b i ∉ W := by
    apply block_of_fresh
    refine hr _ (hsides e).1 _ (hsides e).2 W
      (hsub (memBase (.inr (L.left e)))) (hsize.trans ?_)
    exact Nat.add_le_add cb (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_succ k))
  obtain ⟨m, hm, hmi, hmb⟩ := chooseBlocks k w base P supply
  exact L.isContained_of_routes k a f m
    (Sum.elim_injective.mpr ⟨haf, hmi, fun u t h ↦ hmb t (h ▸ memBase u)⟩) hspoke hm

/-- Direct routing: the row-to-column word already has the required length.
This is the even-difference branch, and also allows `k = 0`. -/
theorem apex_greedy_even (L : Apex.Pattern V E) (k : ℕ) (w v : T) (Z Y : Finset T)
    (hwv : w ≠ v) (hwY : w ∉ Y) (hvZ : v ∉ Z) (hZY : Disjoint Z Y)
    (hZ : Fintype.card V ≤ Z.card) (hY : Fintype.card V ≤ Y.card)
    (hw : ∀ z ∈ Z, G.Adj w z) (hv : ∀ y ∈ Y, G.Adj v y)
    (hr : ∀ z ∈ Z, ∀ y ∈ Y, ∀ W : Finset T, W.card ≤ apexCap L k → Fresh G (k+1) z y W) :
    L.subGraph k ⊑ G :=
  contained_of_supply L k w v Z Y hwv hwY hvZ hZY hZ hY hw hv
    (fun z hz y hy W _ hW ↦ hr z hz y hy W hW)

/-- Prepend `z` to a positive-length route. Its old start `x`, now an
interior, must be fresh; the route itself already excludes `z` internally. -/
private theorem prepend_from_base {k : ℕ} (hk : 1 ≤ k) {z x y : T} {W : Finset T}
    (hz : z ∈ W) (hx : x ∉ W) (hzy : z ≠ y) (hzx : G.Adj z x)
    (hr : Fresh G k x y W) : Fresh G (k + 1) z y W := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨p, hp, he, hav⟩ := hr
  have h₀ : p 0 = x := congrArg Prod.fst he
  have h₁ : p (Fin.last (l+1)) = y := congrArg Prod.snd he
  have hn : z ∉ Set.range p := by
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact hzx.ne (hi.symm.trans h₀)
    | succ i =>
      induction i using Fin.lastCases with
      | last => exact hzy (hi.symm.trans h₁)
      | cast i => exact hav z hz ⟨i.castSucc.succ, by simp, by simp, hi⟩
  refine ⟨Fin.cons z p, ⟨Fin.cons_injective_of_injective hn hp.1, ?_⟩, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact (show G.Adj z (p 0) by rwa [h₀])
    | succ i => exact hp.2 i
  · simpa [Word.ends] using h₁
  · rintro t ht ⟨i, hi₀, hil, hit⟩
    cases i using Fin.cases with
    | zero => exact (Nat.lt_irrefl 0 hi₀)
    | succ i =>
      change p i = t at hit
      by_cases hi : i = 0
      · subst i
        exact hx ((h₀.symm.trans hit) ▸ ht)
      · exact hav t ht ⟨i, Fin.pos_iff_ne_zero.mpr hi, Nat.lt_of_succ_lt_succ hil, hit⟩

/-- Routing with a fresh first edge into `X` (the odd-difference branch).
Only the number of adjacent choices in `X` matters; `X` need not be disjoint
from the apices, old vertices, or even all the columns. -/
theorem apex_greedy_odd [DecidableRel G.Adj]
    (L : Apex.Pattern V E) (k : ℕ) (w v : T) (Z Y X : Finset T)
    (hk : 1 ≤ k) (hwv : w ≠ v) (hwY : w ∉ Y) (hvZ : v ∉ Z) (hZY : Disjoint Z Y)
    (hZ : Fintype.card V ≤ Z.card) (hY : Fintype.card V ≤ Y.card)
    (hw : ∀ z ∈ Z, G.Adj w z) (hv : ∀ y ∈ Y, G.Adj v y)
    (hX : ∀ z ∈ Z, apexCap L k + 1 ≤ (X.filter (G.Adj z)).card)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, ∀ W : Finset T, W.card ≤ apexCap L k → Fresh G k x y W) :
    L.subGraph k ⊑ G := by
  apply contained_of_supply L k w v Z Y hwv hwY hvZ hZY hZ hY hw hv
  intro z hz y hy W hzW hW
  obtain ⟨x, hx, hxW⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hW (hX z hz))
  obtain ⟨hxX, hzx⟩ := mem_filter.mp hx
  exact prepend_from_base hk hzW hxW (fun h ↦ disjoint_left.mp hZY hz (h ▸ hy)) hzx
    (hr x hxX y hy W hW)

end Erdos571.Routing
