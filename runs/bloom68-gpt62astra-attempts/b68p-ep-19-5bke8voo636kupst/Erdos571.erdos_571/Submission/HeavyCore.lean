import Submission.API
import Submission.PathCounts

/-! # A rich core from abundant heavy paths

All counts use ordered vertex sequences. In the final peeling argument a terminal vertex
and a penultimate vertex are different roles, even when their ambient vertex sets overlap.
-/
namespace TuranReal
open Finset Vec

namespace HeavyCore

variable {V : Type} {j : ℕ}

open Classical in
/-- Split at the prescribed interior vertex. Both pieces have bounded multiplicity and
jointly determine the path. -/
private theorem hit_at {A : Finset (Vec V j)} {D i : ℕ} (hsmall : Smaller A D)
    (hi : 0 < i) (hij : i < j) (x y z : V) :
    ((fiber A x y).filter (fun p => atN p i = z)).card ≤ D ^ 2 := by
  classical
  let P := fiber (A.image (seg 0 i)) x z
  let T := fiber (A.image (seg i (j-i))) z y
  have hP : P.card ≤ D := hsmall 0 i hi hij (by omega) x z
  have hT : T.card ≤ D := hsmall i (j-i) (by omega) (by omega) (by omega) z y
  calc
    _ ≤ (P ×ˢ T).card := by
      apply card_le_card_of_injOn (fun p => (seg 0 i p, seg i (j-i) p))
      · intro p hp
        obtain ⟨hp, hz⟩ := mem_filter.mp hp
        obtain ⟨ha, hx, hy⟩ := mem_filter.mp hp
        apply mem_product.mpr
        constructor
        · exact mem_filter.mpr ⟨mem_image_of_mem _ ha, by simpa using hx, by simpa using hz⟩
        · exact mem_filter.mpr ⟨mem_image_of_mem _ ha, by simpa using hz,
            by simpa [show i + (j-i) = j by omega] using hy⟩
      · intro p _ q _ e
        exact eq_of_prefix_suffix (congrArg Prod.fst e) (congrArg Prod.snd e)
    _ = P.card * T.card := card_product ..
    _ ≤ D ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hP hT

/-- A large fiber contains a link avoiding any prescribed set of at most `M` vertices. -/
private theorem link_of_large_fiber {G : SimpleGraph V} {A : Finset (Vec V j)} {M D : ℕ}
    (hpart : Partite A) (hwalk : ∀ p ∈ A, Walk G p) (hsmall : Smaller A D)
    (x y : V) (hbig : j*M*D^2 < (fiber A x y).card) (S : Finset V) (hS : S.card ≤ M) :
    Link G j x y S := by
  classical
  let B := fiber A x y
  let I := (range j).filter (0 < ·)
  let hit (iz : ℕ × V) := B.filter (fun p => atN p iz.1 = iz.2)
  let bad := (I ×ˢ S).biUnion hit
  have hb : bad.card ≤ j*M*D^2 := calc
    _ ≤ (I ×ˢ S).card * D^2 := card_biUnion_le_card_mul _ _ _ (by
      intro ⟨i,z⟩ h
      obtain ⟨hi, _⟩ := mem_product.mp h
      obtain ⟨hij, hi⟩ := mem_filter.mp hi
      exact hit_at hsmall hi (mem_range.mp hij) x y z)
    _ ≤ _ := by
      rw [card_product]
      have hI : I.card ≤ j := (card_filter_le ..).trans_eq (card_range _)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hI hS)
  have hn : ¬ B ⊆ bad := fun h => (hbig.not_ge ((card_le_card h).trans hb))
  obtain ⟨p, hp, hgood⟩ := not_subset.mp hn
  obtain ⟨hpA, hx, hy⟩ := mem_filter.mp hp
  refine ⟨p, ?_, hwalk p hpA, hx, hy, ?_⟩
  · intro i l e
    by_contra h
    exact hpart p hpA p hpA i l h e
  · intro i hi hij hhit
    apply hgood
    exact mem_biUnion.mpr ⟨(i,atN p i), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hij,hi⟩,hhit⟩, mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Ordered distinct choices in a high-degree mark set. The selection retains a
constant fraction of the *weight*, so we need not separately estimate its cardinality. -/
private theorem select_star (ι : Type) [Fintype ι] (X H : Finset V) (N : V → Finset V)
    (wt : V → ℕ) (a c : ℕ) (ha : 0 < a) (hX : X.card ≤ c*a) (hne : H.Nonempty)
    (hsub : ∀ y ∈ H, N y ⊆ X) (hhigh : ∀ y ∈ H, a + Fintype.card ι ≤ (N y).card) :
    ∃ (x : ι ↪ V) (Y : Finset V), (∀ i, x i ∈ X) ∧ Y ⊆ H ∧
      (∀ y ∈ Y, ∀ i, x i ∈ N y) ∧
      (∑ y ∈ H, wt y) ≤ c^(Fintype.card ι) * ∑ y ∈ Y, wt y := by
  classical
  let s := Fintype.card ι
  let E := (univ : Finset (ι ↪ X))
  let R (e : ι ↪ X) (y : V) := ∀ i, (e i : V) ∈ N y
  have hchoices (y : V) (hy : y ∈ H) : a^s ≤ (E.filter (fun e => R e y)).card := by
    let inc : N y ↪ X := ⟨fun u => ⟨u.val, hsub y hy u.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun u : X => u.val) h)⟩
    calc
      a^s ≤ ((N y).card + 1 - s)^s := Nat.pow_le_pow_left (by have := hhigh y hy; dsimp [s]; omega) s
      _ ≤ (N y).card.descFactorial s := Nat.pow_sub_le_descFactorial _ _
      _ = (univ : Finset (ι ↪ N y)).card := by simp [Fintype.card_embedding_eq, s]
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun e : ι ↪ N y => e.trans inc)
        · intro e _
          exact mem_filter.mpr ⟨mem_univ _, fun i => (e i).property⟩
        · intro e _ f _ h
          apply Function.Embedding.ext
          intro i
          exact inc.injective (congrArg (fun g : ι ↪ X => g i) h)
  have hE : E.Nonempty := by
    obtain ⟨y,hy⟩ := hne
    obtain ⟨e,he⟩ := card_pos.mp ((Nat.pow_pos ha).trans_le (hchoices y hy))
    exact ⟨e,(mem_filter.mp he).1⟩
  let Y (e : ι ↪ X) := H.filter (R e)
  let mass (e : ι ↪ X) := ∑ y ∈ Y e, wt y
  obtain ⟨e, _, hmax⟩ := E.exists_max_image mass hE
  refine ⟨e.trans (.subtype _), Y e, fun i => (e i).property, filter_subset ..,
    fun _ hy => (mem_filter.mp hy).2, ?_⟩
  change _ ≤ c^s * mass e
  apply Nat.le_of_mul_le_mul_left (c := a^s) _ (Nat.pow_pos ha)
  calc
    a^s * (∑ y ∈ H, wt y) = ∑ y ∈ H, a^s * wt y := mul_sum ..
    _ ≤ ∑ y ∈ H, (E.filter (fun f => R f y)).card * wt y :=
      sum_le_sum fun y hy => Nat.mul_le_mul_right _ (hchoices y hy)
    _ = ∑ f ∈ E, mass f := by
      simp only [mass, Y, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_filter]
      simp
    _ ≤ E.card * mass e := E.sum_le_card_nsmul _ _ hmax
    _ ≤ (c*a)^s * mass e := by
      apply Nat.mul_le_mul_right
      calc
        E.card = X.card.descFactorial s := by simp [E, s, Fintype.card_embedding_eq]
        _ ≤ X.card^s := Nat.descFactorial_le_pow ..
        _ ≤ (c*a)^s := Nat.pow_le_pow_left hX s
    _ = a^s * (c^s * mass e) := by rw [mul_pow]; ac_rfl

/-- Each row or column of a supported weight matrix costs at most its degree
multiplied by its per-edge charge. -/
private theorem support_sum {α : Type} (B : Finset α) (r : α → Prop) [DecidablePred r]
    (f : α → ℕ) (n : ℕ) (hr : ∀ z, f z ≠ 0 → r z) (hf : ∀ z, f z ≤ n) :
    (∑ z ∈ B, f z) ≤ (B.filter r).card * n := by
  rw [← B.sum_filter_of_ne (p := r) (fun z _ => hr z)]
  exact sum_le_card_nsmul _ _ _ fun z _ => hf z

open Classical in
/-- Peel on the two roles separately. The invariant is strict excess of the path
weight over the total charges of the surviving vertices. -/
private theorem peel {G : SimpleGraph V} [DecidableRel G.Adj] (M : ℕ)
    (W : V → V → ℕ) (a b : V → ℕ)
    (hrow : ∀ y (T : Finset V), (∑ z ∈ T, W y z) ≤ (T.filter (G.Adj y)).card * a y)
    (hcol : ∀ z (T : Finset V), (∑ y ∈ T, W y z) ≤ (T.filter (G.Adj z)).card * b z)
    (Y Z : Finset V)
    (h : M*(∑ y ∈ Y, a y) + M*(∑ z ∈ Z, b z) < ∑ y ∈ Y, ∑ z ∈ Z, W y z) :
    ∃ Y' Z' : Finset V, Y' ⊆ Y ∧ Z' ⊆ Z ∧ Y'.Nonempty ∧ Z'.Nonempty ∧
      (∀ y ∈ Y', M ≤ (Z'.filter (G.Adj y)).card) ∧
      (∀ z ∈ Z', M ≤ (Y'.filter (G.Adj z)).card) := by
  classical
  by_cases hY : ∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card
  · by_cases hZ : ∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card
    · refine ⟨Y, Z, Subset.rfl, Subset.rfl, ?_, ?_, hY, hZ⟩
      · apply nonempty_of_ne_empty; rintro rfl; simp at h
      · apply nonempty_of_ne_empty; rintro rfl; simp at h
    · push Not at hZ
      obtain ⟨z,hz,hdeg⟩ := hZ
      have hcost := (hcol z Y).trans (Nat.mul_le_mul_right (b z) hdeg.le)
      have h' : M*(∑ y ∈ Y, a y) + M*(∑ z' ∈ Z.erase z, b z') <
          ∑ y ∈ Y, ∑ z' ∈ Z.erase z, W y z' := by
        rw [sum_comm] at h ⊢
        rw [← Z.sum_erase_add b hz, Nat.mul_add,
          ← Z.sum_erase_add (fun z' => ∑ y ∈ Y, W y z') hz] at h
        omega
      obtain ⟨Y', Z', h₁, h₂, hs⟩ := peel M W a b hrow hcol Y (Z.erase z) h'
      exact ⟨Y', Z', h₁, h₂.trans (erase_subset ..), hs⟩
  · push Not at hY
    obtain ⟨y,hy,hdeg⟩ := hY
    have hcost := (hrow y Z).trans (Nat.mul_le_mul_right (a y) hdeg.le)
    have h' : M*(∑ y' ∈ Y.erase y, a y') + M*(∑ z ∈ Z, b z) <
        ∑ y' ∈ Y.erase y, ∑ z ∈ Z, W y' z := by
      rw [← Y.sum_erase_add a hy, Nat.mul_add,
        ← Y.sum_erase_add (fun y' => ∑ z ∈ Z, W y' z) hy] at h
      omega
    obtain ⟨Y', Z', h₁, h₂, hs⟩ := peel M W a b hrow hcol (Y.erase y) Z h'
    exact ⟨Y', Z', h₁.trans (erase_subset ..), h₂, hs⟩
termination_by Y.card + Z.card
decreasing_by
  · exact Nat.add_lt_add_left (card_erase_lt_of_mem hz) _
  · exact Nat.add_lt_add_right (card_erase_lt_of_mem hy) _

/-- Grain size for discarding low mark-degrees. -/
private def scale (C K k : ℕ) := 4 * (C*K^k + 1)

/-- Loss in marked pairs when choosing all `s` neighbors of the pole at once. -/
private def loss (s C K k : ℕ) := 2*C * (K*(2*scale C K k))^s

private theorem dense_star (ι : Type) [Fintype ι] {K k d C : ℕ}
    (X Y : Finset V) (N : V → Finset V) (hN : ∀ y ∈ Y, N y ⊆ X)
    (hd : (Fintype.card ι + 1)*scale C K k ≤ d)
    (hX : X.card ≤ K*d) (hY : Y.card ≤ (K*d)^k)
    (hdense : d^(k+1) ≤ C * ∑ y ∈ Y, (N y).card) :
    ∃ (x : ι ↪ V) (Y₀ : Finset V), (∀ i, x i ∈ X) ∧ Y₀ ⊆ Y ∧
      (∀ y ∈ Y₀, ∀ i, x i ∈ N y) ∧
      d^(k+1) ≤ loss (Fintype.card ι) C K k * ∑ y ∈ Y₀, (N y).card := by
  classical
  let s := Fintype.card ι
  let b := scale C K k
  let a := d/b
  let c := K*(2*b)
  have hb : 0 < b := by dsimp [b,scale]; positivity
  have has : s+1 ≤ a := (Nat.le_div_iff_mul_le hb).mpr hd
  have ha : 0 < a := by omega
  have hdpos : 0 < d := (Nat.mul_pos (Nat.succ_pos _) hb).trans_le hd
  have hda : d ≤ 2*b*a := calc
    d ≤ b*(a+1) := (Nat.lt_mul_div_succ d hb).le
    _ ≤ b*(2*a) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hXa : X.card ≤ c*a := hX.trans (by simpa only [c, mul_assoc] using Nat.mul_le_mul_left K hda)
  let wt (y : V) := (N y).card
  let high (y : V) := a + s ≤ wt y
  let H := Y.filter high
  let low := Y.filter (fun y => ¬ high y)
  have hl : (∑ y ∈ low, wt y) ≤ Y.card * (2*a) := calc
    _ ≤ low.card * (2*a) := sum_le_card_nsmul _ _ _ (by
      intro y hy
      have e : ¬ a + s ≤ wt y := (mem_filter.mp hy).2
      omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le ..)
  have hadd : (∑ y ∈ Y, wt y) ≤ (∑ y ∈ H, wt y) + Y.card*(2*a) := by
    rw [← sum_filter_add_sum_filter_not Y high wt]
    exact Nat.add_le_add_left hl _
  have hbudget : 2*(C*(Y.card*(2*a))) ≤ d^(k+1) := calc
    _ ≤ 2*(C*((K*d)^k*(2*a))) := by gcongr
    _ = (4*(C*K^k)*a)*d^k := by rw [mul_pow]; ring
    _ ≤ (b*a)*d^k := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
      dsimp [b,scale]; omega
    _ ≤ d^(k+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
  have hm := hdense.trans (Nat.mul_le_mul_left C hadd)
  rw [Nat.mul_add] at hm
  have hH : d^(k+1) ≤ (2*C)*(∑ y ∈ H, wt y) := by rw [Nat.mul_assoc]; omega
  have hne : H.Nonempty := by
    apply nonempty_of_ne_empty
    intro h
    rw [h] at hH
    have := Nat.pow_pos (n := k+1) hdpos
    simp_all
  obtain ⟨x, Y₀, hx, h₀, hstar, hm₀⟩ := select_star ι X H N wt a c ha hXa hne
    (fun y hy => hN y (mem_filter.mp hy).1) (fun _ hy => (mem_filter.mp hy).2)
  refine ⟨x, Y₀, hx, h₀.trans (filter_subset ..), hstar, ?_⟩
  exact hH.trans (by simpa only [loss, c, b, s, wt, mul_assoc] using Nat.mul_le_mul_left (2*C) hm₀)

private theorem eq_of_first_tail {k : ℕ} {p q : Vec V (k+1)}
    (he : atN p 0 = atN q 0) (ht : seg 1 k p = seg 1 k q) : p = q := by
  funext i
  rw [← atN_val p i, ← atN_val q i]
  by_cases hi : i.val = 0
  · simpa only [hi] using he
  · exact atN_eq_of_seg_eq ht (by omega) (by have := i.isLt; omega)

private theorem eq_of_init_last {k : ℕ} {p q : Vec V (k+1)}
    (ht : seg 0 k p = seg 0 k q) (he : atN p (k+1) = atN q (k+1)) : p = q := by
  funext i
  rw [← atN_val p i, ← atN_val q i]
  by_cases hi : i.val ≤ k
  · exact atN_eq_of_seg_eq ht (Nat.zero_le _) (by omega)
  · have h : i.val = k+1 := by have := i.isLt; omega
    rwa [h]

/-- Fix a popular second vertex `w`. Marks record which ordered endpoint pairs
occur on these paths. At most `D` paths with a given mark pass through this `w`. -/
private theorem marks [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k K d D U L : ℕ} (hk : 0 < k) (hn : 0 < Fintype.card V)
    (hmax : ∀ v, G.degree v ≤ K*d) (A : Finset (Vec V (k+1)))
    (hwalk : ∀ p ∈ A, Walk G p) (hsmall : Smaller A D)
    (hheavy : ∀ p ∈ A, L < (fiber A (atN p 0) (atN p (k+1))).card)
    (hdense : Fintype.card V * d^(k+1) ≤ U*A.card) :
    ∃ (w : V) (Y : Finset V) (N : V → Finset V), Y.card ≤ (K*d)^k ∧
      (∀ y ∈ Y, N y ⊆ G.neighborFinset w) ∧
      (∀ y ∈ Y, ∀ x ∈ N y, L < (fiber A x y).card) ∧
      d^(k+1) ≤ U*D * ∑ y ∈ Y, (N y).card := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  let B (w : V) := A.filter (fun p => atN p 1 = w)
  obtain ⟨w, _, hw⟩ := (univ : Finset V).exists_max_image (fun v => (B v).card) univ_nonempty
  have hA : A.card ≤ Fintype.card V * (B w).card := calc
    _ = ∑ v : V, (B v).card := card_eq_sum_card_fiberwise (f := fun p => atN p 1)
      (fun _ _ => mem_univ _)
    _ ≤ univ.card * (B w).card := sum_le_card_nsmul _ _ _ hw
    _ = _ := by rw [card_univ]
  have hB : d^(k+1) ≤ U*(B w).card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ ≤ U*A.card := hdense
      _ ≤ U*(Fintype.card V * (B w).card) := Nat.mul_le_mul_left _ hA
      _ = _ := by ac_rfl
  let Y := (B w).image (fun p => atN p (k+1))
  let T := (B w).image (seg 1 k)
  have hT : T.card ≤ (K*d)^k := by
    apply walk_count_from hmax _ (w := w)
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact walk_seg (hwalk p (mem_filter.mp hp).1) (by omega)
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      simpa only [atN_seg _ _ _ _ (Nat.zero_le _), Nat.add_zero] using (mem_filter.mp hp).2
  have hY : Y.card ≤ (K*d)^k := calc
    _ ≤ (T.image (fun q => atN q k)).card := by
      apply card_le_card
      intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨seg 1 k p, mem_image_of_mem _ hp, by simp [Nat.add_comm 1 k]⟩
    _ ≤ T.card := card_image_le
    _ ≤ _ := hT
  let E (y : V) := (B w).filter (fun p => atN p (k+1) = y)
  let N (y : V) := (E y).image (fun p => atN p 0)
  refine ⟨w, Y, N, hY, ?_, ?_, ?_⟩
  · intro y _ x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hpA, hw⟩ := mem_filter.mp (mem_filter.mp hp).1
    apply (G.mem_neighborFinset _ _).mpr
    rw [← hw]
    exact (hwalk p hpA 0 (by omega)).symm
  · intro y _ x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,he⟩ := mem_filter.mp hp
    simpa only [he] using hheavy p (mem_filter.mp hb).1
  · have hE (y : V) : (E y).card ≤ D*(N y).card := by
      apply card_le_mul_card_image (f := fun p => atN p 0)
      intro x _
      refine le_trans (card_le_card_of_injOn (t := fiber (A.image (seg 1 k)) w y)
        (seg 1 k) ?_ ?_) (hsmall 1 k hk (by omega) (by omega) w y)
      · intro p hp
        obtain ⟨hb, he⟩ := mem_filter.mp (mem_filter.mp hp).1
        obtain ⟨hpA, hw⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_image_of_mem _ hpA, by simpa using hw,
          by simpa [Nat.add_comm 1 k] using he⟩
      · intro p hp q hq ht
        exact eq_of_first_tail ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) ht
    have hcount : (B w).card ≤ D * ∑ y ∈ Y, (N y).card := calc
      _ = ∑ y ∈ Y, (E y).card := card_eq_sum_card_image _ _
      _ ≤ ∑ y ∈ Y, D*(N y).card := sum_le_sum fun y _ => hE y
      _ = _ := (mul_sum ..).symm
    exact hB.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left U hcount)

/-- Reopen the entire fiber of every marked pair. The weight `W y z` counts paths
from `X` ending in `z,y`; its column charge counts prefixes ending at `z`.
Only `Y` needs to be restricted to the common marked neighborhood. -/
private theorem path_core [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k Δ D L M : ℕ} (hk : 0 < k) (hmax : ∀ v, G.degree v ≤ Δ)
    (A : Finset (Vec V (k+1))) (hwalk : ∀ p ∈ A, Walk G p) (hsmall : Smaller A D)
    (X Y : Finset V) (N : V → Finset V) (hX : X.card ≤ Δ) (hY : Y.card ≤ Δ^k)
    (hN : ∀ y ∈ Y, N y ⊆ X) (hheavy : ∀ y ∈ Y, ∀ x ∈ N y, L < (fiber A x y).card)
    (hcharge : M*(D+1)*Δ^(k+1) < (L+1)*∑ y ∈ Y, (N y).card) :
    ∃ Y' Z' : Finset V, Y' ⊆ Y ∧ Y'.Nonempty ∧ Z'.Nonempty ∧
      (∀ y ∈ Y', M ≤ (Z'.filter (G.Adj y)).card) ∧
      (∀ z ∈ Z', M ≤ (Y'.filter (G.Adj z)).card) := by
  classical
  let Q (y : V) := A.filter (fun p => atN p 0 ∈ X ∧ atN p (k+1) = y)
  let W (y z : V) := ((Q y).filter (fun p => atN p k = z)).card
  let P := (A.image (seg 0 k)).filter (fun r => atN r 0 ∈ X)
  let Pz (z : V) := P.filter (fun r => atN r k = z)
  let b (z : V) := (Pz z).card
  have hP : P.card ≤ X.card * Δ^k := calc
    _ = ∑ x ∈ X, (P.filter (fun r => atN r 0 = x)).card :=
      card_eq_sum_card_fiberwise (fun _ hr => (mem_filter.mp hr).2)
    _ ≤ _ := sum_le_card_nsmul _ _ _ (by
      intro x _
      apply walk_count_from hmax _ (w := x)
      · intro r hr
        obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hr).1).1
        exact walk_seg (hwalk p hp) (by omega)
      · intro r hr; exact (mem_filter.mp hr).2)
  have hb (z : V) : b z ≤ X.card * D := calc
    _ = ∑ x ∈ X, ((Pz z).filter (fun r => atN r 0 = x)).card :=
      card_eq_sum_card_fiberwise (fun _ hr => (mem_filter.mp (mem_filter.mp hr).1).2)
    _ ≤ _ := sum_le_card_nsmul _ _ _ (by
      intro x _
      refine le_trans (card_le_card ?_) (hsmall 0 k hk (by omega) (by omega) x z)
      intro r hr
      obtain ⟨hz,hx⟩ := mem_filter.mp hr
      obtain ⟨hp,hz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,hx,hz⟩)
  have hW (y z : V) : W y z ≤ b z := by
    apply card_le_card_of_injOn (seg 0 k)
    · intro p hp
      obtain ⟨hq,hz⟩ := mem_filter.mp hp
      obtain ⟨hpA,hx,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hpA, by simpa using hx⟩,
        by simpa using hz⟩
    · intro p hp q hq he
      exact eq_of_init_last he (((mem_filter.mp (mem_filter.mp hp).1).2.2).trans
        ((mem_filter.mp (mem_filter.mp hq).1).2.2).symm)
  have hadj (y z : V) (hne : W y z ≠ 0) : G.Adj y z := by
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hq,hz⟩ := mem_filter.mp hp
    obtain ⟨hpA,_,hy⟩ := mem_filter.mp hq
    simpa only [hz,hy] using (hwalk p hpA k (by omega)).symm
  have hrow (y : V) (T : Finset V) :
      (∑ z ∈ T, W y z) ≤ (T.filter (G.Adj y)).card * (X.card*D) :=
    support_sum T _ _ _ (hadj y) (fun z => (hW y z).trans (hb z))
  have hcol (z : V) (T : Finset V) :
      (∑ y ∈ T, W y z) ≤ (T.filter (G.Adj z)).card * b z :=
    support_sum T _ _ _ (fun y h => (hadj y z h).symm) (fun y => hW y z)
  have hbig (y : V) (hy : y ∈ Y) : (L+1)*(N y).card ≤ (Q y).card := calc
    _ = ∑ _x ∈ N y, (L+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ N y, ((Q y).filter (fun p => atN p 0 = x)).card := by
      apply sum_le_sum
      intro x hx
      refine (Nat.succ_le_of_lt (hheavy y hy x hx)).trans (card_le_card ?_)
      intro p hp
      obtain ⟨hpA,h₀,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpA,h₀.symm ▸ hN y hy hx,he⟩,h₀⟩
    _ = ((Q y).filter (fun p => atN p 0 ∈ N y)).card := sum_card_fiberwise_eq_card_filter ..
    _ ≤ _ := card_filter_le ..
  have htotal : (L+1)*(∑ y ∈ Y, (N y).card) ≤ ∑ y ∈ Y, ∑ z : V, W y z := by
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    exact (hbig y hy).trans_eq (card_eq_sum_card_fiberwise (f := fun p => atN p k)
      (fun _ _ => mem_univ _))
  have hcostY : (∑ _y ∈ Y, X.card*D) ≤ D*Δ^(k+1) := calc
    _ = Y.card*(X.card*D) := by simp
    _ ≤ Δ^k*(Δ*D) := Nat.mul_le_mul hY (Nat.mul_le_mul_right D hX)
    _ = _ := by rw [pow_succ]; ac_rfl
  have hcostZ : (∑ z : V, b z) ≤ Δ^(k+1) := calc
    _ = P.card := (card_eq_sum_card_fiberwise (f := fun r => atN r k) (fun _ _ => mem_univ _)).symm
    _ ≤ X.card*Δ^k := hP
    _ ≤ Δ*Δ^k := Nat.mul_le_mul_right _ hX
    _ = _ := (pow_succ' ..).symm
  have hbudget : M*(∑ _y ∈ Y, X.card*D) + M*(∑ z : V, b z) ≤ M*(D+1)*Δ^(k+1) := calc
    _ ≤ M*(D*Δ^(k+1)) + M*Δ^(k+1) := Nat.add_le_add (Nat.mul_le_mul_left _ hcostY)
      (Nat.mul_le_mul_left _ hcostZ)
    _ = _ := by ring
  obtain ⟨Y',Z',hs,_,hr⟩ := peel (G := G) M W (fun _ => X.card*D) b hrow hcol Y univ
    ((hbudget.trans_lt hcharge).trans_le htotal)
  exact ⟨Y', Z', hs, hr⟩

end HeavyCore

open HeavyCore in
/-- Abundance of heavy paths with bounded proper pieces forces a rich core. The
threshold is chosen before the host, and the resulting links avoid an arbitrary
set of at most `M` prohibited internal vertices. -/
theorem heavy_core (F : Shape) (j M K D U : ℕ) (hj : 2 ≤ j) :
    ∃ L : ℕ, D ≤ L ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), 0 < Fintype.card V → L ≤ d → (∀ v, G.degree v ≤ K*d) →
      ∀ A : Finset (Vec V j), Partite A → (∀ p ∈ A, Walk G p) → Smaller A D →
        (∀ p ∈ A, L < (fiber A (atN p 0) (atN p j)).card) →
        Fintype.card V * d^j ≤ U*A.card → Rich F G j M := by
  classical
  cases j with
  | zero => omega
  | succ k =>
    let s := Fintype.card F.V
    let C := U*D
    let E := loss s C K k
    let T := M*(D+1)*K^(k+1)
    let L := D + (s+1)*scale C K k + (k+1)*M*D^2 + T*E + 1
    refine ⟨L, by dsimp only [L]; omega, ?_⟩
    intro V _ G _ d hn hd hmax A hpart hwalk hsmall hheavy hdense
    have hk : 0 < k := by omega
    have hdpos : 0 < d := by dsimp only [L] at hd; omega
    have hscale : (s+1)*scale C K k ≤ d := by dsimp only [L] at hd; omega
    have hav : (k+1)*M*D^2 ≤ L := by dsimp only [L]; omega
    obtain ⟨w,Y,N,hY,hN,hmarked,hm⟩ := marks hk hn hmax A hwalk hsmall hheavy hdense
    let X := G.neighborFinset w
    have hX : X.card ≤ K*d := hmax w
    obtain ⟨x,Y₀,hx,h₀,hstar,hm₀⟩ := dense_star F.V X Y N hN hscale hX hY hm
    let mass := ∑ y ∈ Y₀, (N y).card
    change d^(k+1) ≤ E*mass at hm₀
    have hmass : 0 < mass := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hm₀
      exact (Nat.pow_pos hdpos).not_ge hm₀
    have hcharge : M*(D+1)*(K*d)^(k+1) < (L+1)*mass := calc
      _ = T*d^(k+1) := by rw [mul_pow]; dsimp only [T]; ac_rfl
      _ ≤ T*(E*mass) := Nat.mul_le_mul_left T hm₀
      _ = (T*E)*mass := (Nat.mul_assoc ..).symm
      _ < _ := Nat.mul_lt_mul_of_pos_right (by dsimp only [L]; omega) hmass
    obtain ⟨Y', Z', hYY, hneY, hneZ, hdegY, hdegZ⟩ := path_core hk hmax A hwalk hsmall X Y₀ N
      hX ((card_le_card h₀).trans hY) (fun y hy => hN y (h₀ hy))
      (fun y hy => hmarked y (h₀ hy)) hcharge
    refine ⟨w, x, Y', Z', hneY, hneZ, fun v => (G.mem_neighborFinset _ _).mp (hx v),
      ?_, ?_, ?_⟩
    · intro y hy
      rw [filter_congr_decidable Z' (G.Adj y) (fun _ => Classical.propDecidable _)]
      exact hdegY y hy
    · intro z hz
      rw [filter_congr_decidable Y' (G.Adj z) (fun _ => Classical.propDecidable _)]
      exact hdegZ z hz
    · intro v y hy S hS
      have hy₀ := hYY hy
      exact link_of_large_fiber hpart hwalk hsmall (x v) y
        (hav.trans_lt (hmarked y (h₀ hy₀) (x v) (hstar y hy₀ v))) S hS

end TuranReal
