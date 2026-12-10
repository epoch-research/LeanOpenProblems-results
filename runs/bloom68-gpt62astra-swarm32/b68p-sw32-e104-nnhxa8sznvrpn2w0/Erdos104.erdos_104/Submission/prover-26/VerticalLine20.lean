import Submission.VerticalMobius20
import Submission.VerticalGrid20

/-! # The globally fixed-abscissa pencil

`triples_littleO` bounds **all** scalar triples. No marking, exclusion of
repeated abscissae, or separation assumption on any of the three sets is used.

At a common `x`, two incidences with parameters `s,t` yield a query for the
ordered word `(s,t)`. The diagonal costs only `|S| |X|` in the second moment.
Off the diagonal we use the degree-two graph, rank boxes and three-hit rigidity.
-/

noncomputable section
namespace Erdos104.VerticalLine20
open Finset Filter

/-- The finite scalar triples, in the order `x,y,s`. -/
def triples (X Y S : Finset ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (X ×ˢ (Y ×ˢ S)).filter fun p => Rel p.1 p.2.1 p.2.2

@[simp] theorem mem_triples {X Y S : Finset ℝ} {p : ℝ × ℝ × ℝ} : p ∈ triples X Y S ↔
    p.1 ∈ X ∧ p.2.1 ∈ Y ∧ p.2.2 ∈ S ∧ Rel p.1 p.2.1 p.2.2 := by
  simp [triples, and_assoc]

/-- The one-step Möbius involution (as usual, division is totalized in Lean).
The equivalence below is restricted to the non-pole part that matters here. -/
def mobius (s x : ℝ) := 4*s/(x+s)-s

theorem rel_iff_eq_mobius {x y s : ℝ} (hxs : x+s ≠ 0) : Rel x y s ↔ y = mobius s x := by
  unfold Rel mobius
  rw [eq_sub_iff_add_eq, eq_div_iff hxs, mul_comm (y+s)]

private lemma snd_unique {x y z s : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    (hy : Rel x y s) (hz : Rel x z s) : y = z := by
  have hn := (add_pos_of_nonneg_of_pos hx hs).ne'
  exact ((rel_iff_eq_mobius hn).mp hy).trans ((rel_iff_eq_mobius hn).mp hz).symm

private lemma fst_unique {x z y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s)
    (hx : Rel x y s) (hz : Rel z y s) : x = z := by
  exact add_right_cancel (mul_right_cancel₀ (add_pos_of_nonneg_of_pos hy hs).ne' (hx.trans hz.symm))

open Classical in
/-- All query pairs in the given ranked sample on a word. Using the whole
sample graph only enlarges the set of query pairs produced by actual inputs. -/
def rankHits {m : ℕ} (B : Fin m ↪o ℝ) (w : ℝ × ℝ) : Finset (Fin m × Fin m) :=
  univ.filter fun p => Graph w.1 w.2 (B p.1) (B p.2)

@[simp] lemma mem_rankHits {m : ℕ} {B : Fin m ↪o ℝ} {w : ℝ × ℝ} {p} :
    p ∈ rankHits B w ↔ Graph w.1 w.2 (B p.1) (B p.2) := by simp [rankHits]

/-- The off-diagonal word-hit estimate at every positive block width `k`. -/
theorem sum_rankHits_le {m k : ℕ} (B : Fin m ↪o ℝ) (hk : 0 < k) (S : Finset ℝ)
    (hS : ∀ s ∈ S, 0 < s ∧ s < 4) :
    ∑ w ∈ S.offDiag, (rankHits B w).card ≤ S.card^2 * (16+16*(m/k)) + m^2*k^6 := by
  have occ (w) (hw : w ∈ S.offDiag) : ((rankHits B w).image (RankCurve20.rankBox k k)).card ≤
      8+8*(m/k) := by
    obtain ⟨hs,ht,hst⟩ := mem_offDiag.mp hw
    have hn := wordPoly_ne_zero (hS _ hs).1 (hS _ ht).1 hst
    have hd := totalDegree_wordPoly_le w.1 w.2
    have h := RankCurve20.occupied_card_le_real B B hk hk hn (rankHits B w) (fun p hp =>
      (eval_wordPoly_iff ..).mpr (mem_rankHits.mp hp))
    apply h.trans
    calc _ ≤ 2*(2+2+2*(m/k+m/k)) := Nat.mul_le_mul hd (by omega)
         _ = _ := by ring
  let point (p : Fin m × Fin m) := (B p.1, B p.2)
  have hinj : Function.Injective point := fun p q he =>
    Prod.ext (B.injective (congrArg Prod.fst he)) (B.injective (congrArg Prod.snd he))
  have ht : ThreeDetermine S.offDiag (rankHits B) := by
    intro w hw v hv a b c hab hac hbc ha hb hc hA hB hC
    obtain ⟨hs,ht,hst⟩ := mem_offDiag.mp hw
    obtain ⟨hS',hT',_⟩ := mem_offDiag.mp hv
    exact word_eq_of_three (p := point a) (q := point b) (r := point c)
      (hS _ hs) (hS _ ht) (hS _ hS') (hS _ hT') hst (hinj.ne hab) (hinj.ne hac) (hinj.ne hbc)
      (mem_rankHits.mp ha) (mem_rankHits.mp hb) (mem_rankHits.mp hc)
      (mem_rankHits.mp hA) (mem_rankHits.mp hB) (mem_rankHits.mp hC)
  have h := grid_count S.offDiag (rankHits B) (RankCurve20.rankBox k k) (rankSlot hk)
    (eq_of_rankBox_slot hk) occ ht
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have hcard : S.offDiag.card ≤ S.card^2 := by rw [offDiag_card, sq]; omega
  calc _ ≤ _ := h
       _ ≤ S.card^2*(2*(8+8*(m/k))) + (m*m)*(k*k)^3 := by gcongr
       _ = _ := by ring

private def Reach (Y : Finset ℝ) (x s : ℝ) := ∃ y ∈ Y, Rel x y s

open Classical in
private def row (Y S : Finset ℝ) (x : ℝ) := S.filter (Reach Y x)

private lemma count_rows (X Y S : Finset ℝ) (hX : ∀ x ∈ X, 0 ≤ x) (hS : ∀ s ∈ S, 0 < s) :
    (triples X Y S).card = ∑ x ∈ X, (row Y S x).card := by
  classical
  let A := (X ×ˢ S).filter fun q => Reach Y q.1 q.2
  have he : (triples X Y S).card = A.card := by
    apply card_nbij (fun p => (p.1, p.2.2))
    · intro p hp
      obtain ⟨hx,hy,hs,hr⟩ := mem_triples.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hs⟩, p.2.1, hy, hr⟩
    · rintro ⟨x,y,s⟩ hp ⟨x',y',s'⟩ hp' he
      change (x,s) = (x',s') at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨hx,_,hs,h⟩ := mem_triples.mp hp
      obtain rfl := snd_unique (hX _ hx) (hS _ hs) h (mem_triples.mp hp').2.2.2
      rfl
    · rintro ⟨x,s⟩ hp
      obtain ⟨hm,y,hy,hr⟩ := mem_filter.mp hp
      exact ⟨(x,y,s), mem_triples.mpr ⟨(mem_product.mp hm).1, hy, (mem_product.mp hm).2, hr⟩, rfl⟩
  simp only [he, A, row, card_filter, sum_product]

private def shared (Y : Finset ℝ) (x : ℝ) (w : ℝ × ℝ) := Reach Y x w.1 ∧ Reach Y x w.2

open Classical in
private lemma shared_count (X Y S : Finset ℝ) :
    ∑ x ∈ X, (row Y S x).card^2 = ∑ w ∈ S ×ˢ S, (X.bipartiteBelow (shared Y) w).card := by
  have hd (x : ℝ) : ((S ×ˢ S).bipartiteAbove (shared Y) x).card = (row Y S x).card ^ 2 := by
    have he : (S ×ˢ S).bipartiteAbove (shared Y) x = row Y S x ×ˢ row Y S x := by
      ext p; simp [shared, row, and_assoc, and_left_comm]
    rw [he, card_product, sq]
  simpa only [hd] using sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := X) (t := S ×ˢ S) (shared Y)

open Classical in
/-- A fixed word has at most one common scalar input per actual query. -/
private lemma shared_le_hits (X Y : Finset ℝ) (hY : ∀ y ∈ Y, 0 ≤ y)
    (w : ℝ × ℝ) (hs : 0 < w.1) :
    (X.bipartiteBelow (shared Y) w).card ≤ (rankHits (Y.orderEmbOfFin rfl) w).card := by
  let B := Y.orderEmbOfFin rfl
  have find (y : ℝ) (hy : y ∈ Y) : ∃ i, B i = y := (Y.range_orderEmbOfFin rfl).ge hy
  apply card_le_card_of_forall_subsingleton (fun x (p : Fin Y.card × Fin Y.card) =>
    Rel x (B p.1) w.1 ∧ Rel x (B p.2) w.2)
  · intro x hx
    obtain ⟨⟨y,hy,h⟩,z,hz,h'⟩ := (mem_bipartiteBelow _).mp hx |>.2
    obtain ⟨i,rfl⟩ := find y hy
    obtain ⟨j,rfl⟩ := find z hz
    exact ⟨(i,j), mem_rankHits.mpr (graph_of_rel h h'), h, h'⟩
  · intro p _ x hx z hz
    exact fst_unique (hY _ (Y.orderEmbOfFin_mem rfl p.1)) hs hx.2.1 hz.2.1

/-- A finite second-moment bound, uniform even for empty inputs. `n^3` times
the constant `1` inside `17` is the entire contribution of repeated words.
The rank-grid error has size `k^6 n^3` after Cauchy. -/
theorem triples_sq_le {n k : ℕ} (hk : 0 < k) (X Y S : Finset ℝ)
    (hnX : X.card ≤ n) (hnY : Y.card ≤ n) (hnS : S.card ≤ n)
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y) (hS : ∀ s ∈ S, 0 < s ∧ s < 4) :
    (triples X Y S).card ^ 2 ≤ n^3 * (17 + 16*(n/k) + k^6) := by
  classical
  let inputs (w : ℝ × ℝ) := (X.bipartiteBelow (shared Y) w).card
  have hd : ∑ w ∈ S.diag, inputs w ≤ n*n := by
    calc _ ≤ S.diag.card * X.card := S.diag.sum_le_card_nsmul inputs _ (fun _ _ => card_filter_le ..)
         _ ≤ _ := by rw [diag_card]; exact Nat.mul_le_mul hnS hnX
  have hoff : ∑ w ∈ S.offDiag, inputs w ≤ n^2 * (16+16*(n/k)) + n^2*k^6 := by
    calc _ ≤ ∑ w ∈ S.offDiag, (rankHits (Y.orderEmbOfFin rfl) w).card := sum_le_sum fun w hw =>
           shared_le_hits _ _ hY w (hS _ (mem_offDiag.mp hw).1).1
         _ ≤ _ := sum_rankHits_le _ hk S hS
         _ ≤ _ := by gcongr
  have henergy : ∑ x ∈ X, (row Y S x).card^2 ≤ n*n + (n^2*(16+16*(n/k)) + n^2*k^6) := by
    rw [shared_count, ← S.diag_union_offDiag, sum_union (disjoint_diag_offDiag S)]
    exact Nat.add_le_add hd hoff
  rw [count_rows X Y S hX (fun s hs => (hS s hs).1)]
  calc _ ≤ X.card * ∑ x ∈ X, (row Y S x).card^2 := sq_sum_le_card_mul_sum_sq
       _ ≤ _ := Nat.mul_le_mul hnX henergy
       _ = _ := by ring

/-- Uniform little-o of `n²` for all the scalar triples in the pencil. The
quantifier over sets is *inside* the eventual bound. -/
theorem triples_littleO (K : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ X Y S : Finset ℝ, X.card ≤ n → Y.card ≤ n → S.card ≤ n →
    (∀ x ∈ X, 0 ≤ x) → (∀ y ∈ Y, 0 ≤ y) → (∀ s ∈ S, 0 < s ∧ s < 4) →
    K * (triples X Y S).card ≤ n^2 := by
  let k := 32*K^2+1
  have hk : 0 < k := by dsimp [k]; omega
  filter_upwards [eventually_ge_atTop (2*(K^2*(17+k^6)))] with n hn
  intro X Y S hnX hnY hnS hX hY hS
  have e := triples_sq_le hk X Y S hnX hnY hnS hX hY hS
  have hdiv : 2*(K^2*(16*(n/k))) ≤ n := calc
    _ = (32*K^2)*(n/k) := by ring
    _ ≤ k*(n/k) := Nat.mul_le_mul_right _ (by dsimp [k]; omega)
    _ ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self ..
  have hscale : K^2*(17+16*(n/k)+k^6) ≤ n := by
    have eq : K^2*(17+16*(n/k)+k^6) = K^2*(17+k^6) + K^2*(16*(n/k)) := by ring
    rw [eq]; omega
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
  calc (K * (triples X Y S).card)^2 = K^2 * (triples X Y S).card^2 := mul_pow ..
       _ ≤ _ := Nat.mul_le_mul_left _ e
       _ = n^3 * (K^2*(17+16*(n/k)+k^6)) := by ring
       _ ≤ n^3*n := Nat.mul_le_mul_left _ hscale
       _ = (n^2)^2 := by ring

/-- Signed abscissae and heights, before taking the three squares. -/
def signedTriples (u : ℝ) (A B V : Finset ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (A ×ˢ (B ×ˢ V)).filter fun p => Rel ((p.1-u)^2) ((p.2.1-u)^2) (p.2.2^2)

private lemma square_fiber_le (A : Finset ℝ) (u v : ℝ) :
    (A.filter fun a => (a-u)^2 = v).card ≤ 2 := by
  let F := A.filter fun a => (a-u)^2 = v
  change F.card ≤ 2
  rcases F.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  apply (card_le_card (t := {x,2*u-x}) ?_).trans card_le_two
  intro z hz
  have he : (z-u)^2 = (x-u)^2 := (mem_filter.mp hz).2.trans (mem_filter.mp hx).2.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact mem_insert.mpr (Or.inl (by linarith))
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by linarith)))

/-- The only multiplicity in the signed lift is at most two per coordinate.
No canonical choices of a sign or a marked witness are required. -/
theorem signedTriples_card_le (u : ℝ) (A B V : Finset ℝ) :
    (signedTriples u A B V).card ≤ 8 *
      (triples (A.image fun a => (a-u)^2) (B.image fun b => (b-u)^2) (V.image fun v => v^2)).card := by
  let π (p : ℝ × ℝ × ℝ) := ((p.1-u)^2, (p.2.1-u)^2, p.2.2^2)
  refine card_le_mul_card_image_of_maps_to (f := π) ?_ 8 ?_
  · intro p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,hv⟩ : p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ V := by simpa using hm
    exact mem_triples.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, mem_image_of_mem _ hv, hr⟩
  · intro q _
    let AA := A.filter fun a => (a-u)^2 = q.1
    let BB := B.filter fun b => (b-u)^2 = q.2.1
    let VV := V.filter fun v => v^2 = q.2.2
    calc _ ≤ (AA ×ˢ (BB ×ˢ VV)).card := by
           apply card_le_card
           intro p hp
           obtain ⟨hm,he⟩ := mem_filter.mp hp
           obtain ⟨hh,_⟩ := mem_filter.mp hm
           have ⟨ha,hb,hv⟩ : p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ V := by simpa using hh
           exact mem_product.mpr ⟨mem_filter.mpr ⟨ha, congrArg Prod.fst he⟩, mem_product.mpr
             ⟨mem_filter.mpr ⟨hb, congrArg (fun t => t.2.1) he⟩, mem_filter.mpr ⟨hv, congrArg (fun t => t.2.2) he⟩⟩⟩
         _ ≤ 2*(2*2) := by
           simp only [card_product]
           exact Nat.mul_le_mul (square_fiber_le A u _) (Nat.mul_le_mul (square_fiber_le B u _)
             (by simpa [VV] using square_fiber_le V 0 q.2.2))
         _ = 8 := rfl

/-- In the original signed coordinates the saving is uniform also in the shared abscissa `u`. -/
theorem signedTriples_littleO (K : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (u : ℝ) (A B V : Finset ℝ), A.card ≤ n → B.card ≤ n → V.card ≤ n →
    (∀ v ∈ V, 0 < v^2 ∧ v^2 < 4) → K * (signedTriples u A B V).card ≤ n^2 := by
  filter_upwards [triples_littleO (K*8)] with n hn
  intro u A B V hA hB hV hpos
  have hnonneg (D : Finset ℝ) (x : ℝ) (hx : x ∈ D.image fun a => (a-u)^2) : 0 ≤ x := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact sq_nonneg _
  have h := hn _ _ _ (card_image_le.trans hA) (card_image_le.trans hB) (card_image_le.trans hV)
    (hnonneg A) (hnonneg B) (fun s hs => by obtain ⟨v,hv,rfl⟩ := mem_image.mp hs; exact hpos v hv)
  exact (Nat.mul_le_mul_left K (signedTriples_card_le u A B V)).trans (by rwa [← mul_assoc])

end Erdos104.VerticalLine20
