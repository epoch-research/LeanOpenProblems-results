import Submission.SafePath

/-!
# Multiplicity of simple paths through a fixed interior point

If the two proper subpath multiplicities at a split are bounded by `C`,
then at most `C^2` admissible paths between prescribed endpoints have prescribed
value at that split. This gives a path avoiding a bounded forbidden set whenever
the total number of admissible paths with the prescribed endpoints is large enough.
-/

namespace Erdos571

variable {V : Type*}

/-- The tuple for a subpath with offset `a` and length `t` (in edges). -/
def tupleSeg {l : ℕ} (p : Fin (l+1) → V) (a t : ℕ) (h : a+t ≤ l) : Fin (t+1) → V :=
  fun i => p ⟨a+i.val, by omega⟩

@[simp] lemma tupleSeg_apply {l : ℕ} (p : Fin (l+1) → V) (a t : ℕ) (h : a+t ≤ l)
    (i : Fin (t+1)) : tupleSeg p a t h i = p ⟨a+i.val, by omega⟩ := rfl

lemma tupleSeg_tupleSeg {l : ℕ} (p : Fin (l+1) → V) (a t : ℕ) (h : a+t ≤ l)
    (b s : ℕ) (h' : b+s ≤ t) :
    tupleSeg (tupleSeg p a t h) b s h' = tupleSeg p (a+b) s (by omega) := by
  funext i
  simp [Nat.add_assoc]

/-- A finite family's fiber at a prescribed pair of endpoints. -/
noncomputable def endFiber {j : ℕ} (S : Finset (Fin (j+1) → V)) (x y : V) :
    Finset (Fin (j+1) → V) := by
  classical exact S.filter fun p => p 0 = x ∧ p (Fin.last j) = y

@[simp] lemma mem_endFiber {j : ℕ} {S : Finset (Fin (j+1) → V)} {x y : V} {p} :
    p ∈ endFiber S x y ↔ p ∈ S ∧ p 0 = x ∧ p (Fin.last j) = y := by
  classical simp [endFiber]

/-- Images of a family of tuples under restriction to the specified interval. -/
noncomputable def segFamily {l : ℕ} (S : Finset (Fin (l+1) → V)) (a t : ℕ)
    (h : a+t ≤ l) : Finset (Fin (t+1) → V) := by
  classical exact S.image fun p => tupleSeg p a t h

@[simp] lemma mem_segFamily {l : ℕ} {S : Finset (Fin (l+1) → V)} {a t : ℕ}
    {h : a+t ≤ l} {q} : q ∈ segFamily S a t h ↔ ∃ p ∈ S, tupleSeg p a t h = q := by
  classical simp [segFamily]

lemma segFamily_mono {l : ℕ} {S S' : Finset (Fin (l+1) → V)} (hin : S ⊆ S')
    {a t : ℕ} {h : a+t ≤ l} : segFamily S a t h ⊆ segFamily S' a t h := by
  classical exact Finset.image_subset_image hin

@[simp] lemma segFamily_segFamily {l : ℕ} (S : Finset (Fin (l+1) → V)) (a t : ℕ)
    (h : a+t ≤ l) (b s : ℕ) (h' : b+s ≤ t) :
    segFamily (segFamily S a t h) b s h' = segFamily S (a+b) s (by omega) := by
  classical simp [segFamily, Finset.image_image, Function.comp_def, tupleSeg_tupleSeg]

lemma endFiber_mono {j : ℕ} {S S' : Finset (Fin (j+1) → V)} (h : S ⊆ S') (x y : V) :
    endFiber S x y ⊆ endFiber S' x y := by
  classical exact Finset.filter_subset_filter _ h

/-- A two-part specification completely determines the whole tuple. -/
lemma tupleSeg_split_injective {j : ℕ} (i : Fin (j+1)) :
    Function.Injective (fun p : Fin (j+1)→ V =>
      (tupleSeg p 0 i.val (by omega), tupleSeg p i.val (j-i.val) (by omega))) := by
  intro p q h
  have hL := congrArg Prod.fst h
  have hR := congrArg Prod.snd h
  funext n
  by_cases hn : n.val ≤ i.val
  · have he := congrFun hL (⟨n.val, by omega⟩ : Fin (i.val+1))
    simpa using he
  · have he := congrFun hR (⟨n.val-i.val, by omega⟩ : Fin (j-i.val+1))
    change p ⟨i.val+(n.val-i.val),_⟩ = q ⟨i.val+(n.val-i.val),_⟩ at he
    simpa [Nat.add_sub_of_le (show i.val ≤ n.val by omega)] using he

/-- Upper bound on the size of a family with prescribed values at `0,i,j`. -/
lemma card_split_le {j : ℕ} [DecidableEq V] (S : Finset (Fin (j+1) → V))
    (i : Fin (j+1)) (x z y : V) :
    ((endFiber S x y).filter fun p => p i = z).card ≤
      (endFiber (segFamily S 0 i.val (by omega)) x z).card *
      (endFiber (segFamily S i.val (j-i.val) (by omega)) z y).card := by
  classical
  let L (p : Fin (j+1) → V) := tupleSeg p 0 i.val (by omega)
  let R (p : Fin (j+1) → V) := tupleSeg p i.val (j-i.val) (by omega)
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => (L p, R p)) _ (tupleSeg_split_injective i).injOn
  intro p hp
  obtain ⟨⟨hpS, h0, hj⟩, hi⟩ := Finset.mem_filter.mp hp |>.imp_left mem_endFiber.mp
  refine Finset.mem_product.mpr ⟨mem_endFiber.mpr ⟨mem_segFamily.mpr ⟨p,hpS,rfl⟩, ?_, ?_⟩,
    mem_endFiber.mpr ⟨mem_segFamily.mpr ⟨p,hpS,rfl⟩, ?_, ?_⟩⟩
  · simpa [L] using h0
  · simpa [L, Fin.last] using hi
  · simpa [R] using hi
  · change p ⟨i.val + (j-i.val),_⟩ = y
    simpa [Fin.last, Nat.add_sub_of_le (show i.val ≤ j by omega)] using hj

/-- If each split is bounded, a large family with the same endpoints contains a
member missing any specified set of vertices internally. -/
lemma exists_avoiding_of_split_bound {j B : ℕ} [DecidableEq V]
    (S : Finset (Fin (j+1) → V)) (F : Finset V) (x y : V)
    (hsplit : ∀ i : Fin (j+1), 0 < i.val → i.val < j → ∀ z ∈ F,
      ((endFiber S x y).filter fun p => p i = z).card ≤ B)
    (hbig : (j+1)*F.card*B < (endFiber S x y).card) :
    ∃ p ∈ endFiber S x y, ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ F := by
  classical
  let I := (Finset.univ : Finset (Fin (j+1))).filter fun i => 0 < i.val ∧ i.val < j
  let T := endFiber S x y
  by_contra! hbad
  have hcover : T ⊆ I.biUnion (fun i => T.filter fun p => p i ∈ F) := by
    intro p hp
    obtain ⟨i, h0, hj, hF⟩ := hbad p hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0,hj⟩,
      Finset.mem_filter.mpr ⟨hp,hF⟩⟩
  have hb (i : Fin (j+1)) (hi : i ∈ I) : (T.filter fun p => p i ∈ F).card ≤ F.card*B := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    have H : 0 < i.val ∧ i.val < j := (Finset.mem_filter.mp hi).2
    simpa using Finset.sum_le_card_nsmul F _ B (hsplit i H.1 H.2)
  have hi : I.card ≤ j+1 := by exact (Finset.card_filter_le ..).trans (by simp)
  have hle := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hle' : T.card ≤ I.card * (F.card * B) := hle.trans (by
    simpa using Finset.sum_le_card_nsmul I _ _ hb)
  exact hbig.not_ge (hle'.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hi))

/-- Upper bounds for the endpoint fibers of all proper interval projections. -/
def ProperSegBound {j : ℕ} (S : Finset (Fin (j+1) → V)) (C : ℕ) : Prop :=
  ∀ (a t : ℕ) (h : a+t ≤ j), 0 < t → t < j → ∀ u v : V,
    (endFiber (segFamily S a t h) u v).card ≤ C

/-- Heavy clean families produce rich paths. -/
theorem rich_of_endFiber_large {G : SimpleGraph V} {j C B : ℕ}
    {S : Finset (Fin (j+1) → V)}
    (hwalk : ∀ p ∈ S, (∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)) ∧ Function.Injective p)
    (hsub : ProperSegBound S C) (x y : V)
    (hbig : (j+1)*B*(C*C) < (endFiber S x y).card) : RichPath G j x y B := by
  classical
  intro F hF
  have hsplit (i : Fin (j+1)) (h0 : 0 < i.val) (hj : i.val < j) (z : V) :
      ((endFiber S x y).filter fun p => p i = z).card ≤ C*C :=
    (card_split_le S i x z y).trans <| Nat.mul_le_mul
      (hsub 0 i.val (by omega) h0 hj _ _)
      (hsub i.val (j-i.val) (by omega) (by omega) (by omega) _ _)
  obtain ⟨p, hp, hsafe⟩ := exists_avoiding_of_split_bound S F x y
    (fun i h0 hj z _ => hsplit i h0 hj z)
    ((Nat.mul_le_mul_right (C*C) (Nat.mul_le_mul_left _ hF)).trans_lt hbig)
  obtain ⟨hpS, hx, hy⟩ := mem_endFiber.mp hp
  exact ⟨p,hx,hy,(hwalk p hpS).1,(hwalk p hpS).2,hsafe⟩

/-- Richness gives many choices for the penultimate vertex. Here `Z` may be any
superset of the endpoints of all length-`j-1` walks from `x`. -/
theorem RichPath.lt_card_good_penult [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {j B : ℕ} (hj : 2 ≤ j) {x y : V} (h : RichPath G j x y B)
    (Z : Finset V) (hZ : ∀ p : Fin ((j-1)+1) → V, p 0 = x →
      (∀ i : Fin (j-1), G.Adj (p i.castSucc) (p i.succ)) → p (Fin.last (j-1)) ∈ Z) :
    B < (Z.filter (G.Adj y)).card := by
  classical
  by_contra! hle
  obtain ⟨p,hx,hy,hw,_,hf⟩ := h _ hle
  let i : Fin j := ⟨j-1,by omega⟩
  let pre : Fin ((j-1)+1) → V := fun z => p ⟨z.val,by omega⟩
  have hz : p i.castSucc ∈ Z := hZ pre hx (fun a => hw ⟨a.val,by omega⟩)
  have hlast : i.succ = Fin.last j := by ext; dsimp [i,Fin.last]; omega
  have hadj := hw i
  rw [hlast,hy] at hadj
  exact hf i.castSucc (by dsimp [i]; omega) (by dsimp [i]; omega)
    (Finset.mem_filter.mpr ⟨hz,hadj.symm⟩)

end Erdos571
