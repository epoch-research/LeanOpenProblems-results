import Submission.Caps

/-!
# Matching two short pairs of labels

First discard positions with too few usable right extensions. In blocks of length `D`,
match positions to other positions, and then match the resulting ordered pairs by *both*
of their labels. Swapping the short pairs, we can assume that the first gap is at least
the second. Finally fix both gap sizes by the pigeonhole principle.
-/
namespace Erdos478
open Finset
variable {α β : Type*} {p D N L Q M : ℕ}

/-- Right extensions of `y` that end in `S`, of length in `(D,N)`. -/
def exts (S : Finset ℕ) (D N y : ℕ) := (range N).filter fun k => D < k ∧ y+k ∈ S

lemma mem_exts {S : Finset ℕ} {y k : ℕ} :
    k ∈ exts S D N y ↔ k < N ∧ D < k ∧ y+k ∈ S := by simp [exts]

def core (S : Finset ℕ) (D N L : ℕ) := S.filter fun u => N ≤ u ∧ L ≤ #(exts S D N u)

lemma mem_core {S : Finset ℕ} {u : ℕ} :
    u ∈ core S D N L ↔ u ∈ S ∧ N ≤ u ∧ L ≤ #(exts S D N u) := mem_filter

lemma sub_lt_block {u v : ℕ} (hN : 0 < N) (h : u/N = v/N) : v-u < N := by
  have hu := Nat.mul_div_le u N
  have hv := Nat.lt_mul_div_succ v hN
  rw [← h, Nat.mul_add, Nat.mul_one] at hv
  omega

lemma card_core (S : Finset ℕ) (D L : ℕ) (hp : ∀ u ∈ S, u < p) (hN : 0 < N) (hQ : p ≤ Q*N) :
    #S ≤ #(core S D N L) + (N + Q*(D+1+L)) := by
  have hc : Cap (fun u => u ∈ S ∧ #(exts S D N u) < L) (Q*(D+1+L)) := by
    refine Cap.split (fun u => u/N) (Cap.lt Q)
      (fun u hu => (Nat.div_lt_iff_lt_mul hN).mpr ((hp u hu.1).trans_le hQ)) ?_
    intro q _ T hT
    rcases T.eq_empty_or_nonempty with h|h
    · simp [h]
    let y := T.min' h
    have hy : y ∈ T := T.min'_mem h
    have he := (hT y hy).1.2
    have hm : ∀ u ∈ T, y ≤ u := fun _ hu => T.min'_le _ hu
    refine (card_le_card_of_injOn (s := T) (t := range (D+1) ∪ exts S D N y) (fun u => u-y)
      ?_ ?_).trans ((card_union_le _ _).trans ?_)
    · intro u hu
      have hs := (hT y hy).2.trans (hT u hu).2.symm
      by_cases hd : D < u-y
      · exact mem_union_right _ (mem_exts.mpr ⟨sub_lt_block hN hs,hd,by
          rw [Nat.add_sub_of_le (hm u hu)]; exact (hT u hu).1.1⟩)
      · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hd)))
    · intro u hu v hv e
      have := hm u hu
      have := hm v hv
      dsimp at e
      omega
    · rw [card_range]; omega
  rw [← card_filter_add_card_filter_not (fun u => N ≤ u ∧ L ≤ #(exts S D N u))]
  refine Nat.add_le_add_left ?_ _
  apply (Cap.lt N).disj hc
  intro u hu
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  exact or_iff_not_imp_left.mpr fun h => ⟨hu, lt_of_not_ge fun he => hn ⟨le_of_not_gt h,he⟩⟩

section
variable [DecidableEq α] [DecidableEq β]

/-- Ordered, distinct pairs with equal `f` labels, oriented by a weight. -/
def pairs (S : Finset α) (f : α → β) (r : α → ℕ) :=
  (coll S f).filter fun q => q.1 ≠ q.2 ∧ r q.1 ≤ r q.2

lemma mem_pairs {S : Finset α} {f : α → β} {r : α → ℕ} {q : α × α} :
    q ∈ pairs S f r ↔ q.1 ∈ S ∧ q.2 ∈ S ∧ f q.1 = f q.2 ∧ q.1 ≠ q.2 ∧ r q.1 ≤ r q.2 := by
  simp only [pairs, mem_filter, mem_coll, and_assoc]

lemma coll_le_pairs (S : Finset α) (f : α → β) (r : α → ℕ) :
    #(coll S f) ≤ #S + 2 * #(pairs S f r) := by
  let P := pairs S f r
  have hs : coll S f ⊆ (S.image fun x => (x,x)) ∪ (P ∪ P.image Prod.swap) := by
    rintro ⟨u,v⟩ hv
    obtain ⟨hu,hv,he⟩ := mem_coll.mp hv
    by_cases huv : u = v
    · subst v; exact mem_union_left _ (mem_image_of_mem _ hu)
    refine mem_union_right _ ?_
    rcases le_total (r u) (r v) with h|h
    · exact mem_union_left _ (mem_pairs.mpr ⟨hu,hv,he,huv,h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(v,u),mem_pairs.mpr ⟨hv,hu,he.symm,Ne.symm huv,h⟩,rfl⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))))

lemma many_pairs (S : Finset α) (f : α → β) (r : α → ℕ) (him : #(S.image f) ≤ Q)
    (hq : 0 < Q) (hS : 2*Q ≤ #S) (hm : 4*Q*M ≤ (#S)^2) : M ≤ #(pairs S f r) := by
  have he := (collision_sq S f).trans (Nat.mul_le_mul him (coll_le_pairs S f r))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*Q by omega)
  nlinarith [Nat.mul_le_mul_right (#S) hS]

end

abbrev Edge := ℕ × ℕ

def gap (a : Edge) : ℕ := a.2 - a.1

def edgeLabel (F : ℕ → α) (a : Edge) : α × α := (F a.1, F a.2)

def gaps (q : Edge × Edge) : ℕ × ℕ := (gap q.1, gap q.2)

/-- The two pairs have given lengths and the same ordered labels, but are distinct. -/
def matched (U : Finset ℕ) (F : ℕ → α) (d h u y : ℕ) : Prop :=
  u ∈ U ∧ y ∈ U ∧ u+d ∈ U ∧ y+h ∈ U ∧ F u = F y ∧ F (u+d) = F (y+h) ∧ (d = h → y ≠ u)

lemma short_props {a : Edge} {U : Finset ℕ} (hD : 0 < D)
    (ha : a ∈ pairs U (fun u => u/D) id) :
    a.1 ∈ U ∧ a.2 ∈ U ∧ 0 < gap a ∧ gap a < D ∧ a.1 + gap a = a.2 := by
  obtain ⟨hu,hv,he,hne,hlt⟩ := mem_pairs.mp ha
  exact ⟨hu,hv,Nat.sub_pos_of_lt (lt_of_le_of_ne hlt hne),sub_lt_block hD he,
    Nat.add_sub_of_le hlt⟩

lemma exists_matches {U : Finset ℕ} {A : Finset α} (F : ℕ → α)
    (hD : 0 < D) (hq : 0 < Q) (hp : ∀ u ∈ U, u < p) (hQ : p ≤ Q*D)
    (hF : ∀ u ∈ U, F u ∈ A) (hU : 2*Q ≤ #U) (hl : 4*Q*L ≤ (#U)^2)
    (hb : 0 < N) (hA : #A*#A ≤ N) (hL : 2*N ≤ L) (hM : 0 < M) (hm : 4*N*(D*D*M) ≤ L^2) :
    ∃ d h, 0 < h ∧ h ≤ d ∧ d < D ∧ ∃ V : Finset (ℕ × ℕ), M ≤ #V ∧
      ∀ a ∈ V, matched U F d h a.1 a.2 := by
  classical
  let E := pairs U (fun u => u/D) id
  have he : L ≤ #E := by
    refine many_pairs _ _ _ ?_ hq hU hl
    refine (card_le_card (t := range Q) ?_).trans (le_of_eq (card_range Q))
    intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr ((hp u hu).trans_le hQ))
  let R := pairs E (edgeLabel F) gap
  have hr : D*D*M ≤ #R := by
    refine many_pairs _ _ _ ?_ hb (hL.trans he) (hm.trans (Nat.pow_le_pow_left he 2))
    refine (card_le_card (t := A ×ˢ A) ?_).trans (by rw [card_product]; exact hA)
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨hu,hv,_⟩ := short_props hD ha
    exact mem_product.mpr ⟨hF _ hu,hF _ hv⟩
  have hf : ∀ q ∈ R, gaps q ∈ range D ×ˢ range D := by
    intro q hq
    obtain ⟨ha,hb,_⟩ := mem_pairs.mp hq
    exact mem_product.mpr ⟨mem_range.mpr (short_props hD ha).2.2.2.1,
      mem_range.mpr (short_props hD hb).2.2.2.1⟩
  have h0 : (range D ×ˢ range D).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hD,mem_range.mpr hD⟩⟩
  obtain ⟨⟨h,d⟩,hd,hB⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (n := M) hf h0
    (by simpa using hr)
  let B := R.filter (fun q => gaps q = (h,d))
  have hx : ∀ q ∈ B, 0 < h ∧ h ≤ d ∧ d < D ∧ matched U F d h q.2.1 q.1.1 ∧
      q = ((q.1.1,q.1.1+h),(q.2.1,q.2.1+d)) := by
    rintro ⟨⟨u,v⟩,⟨y,z⟩⟩ hq
    obtain ⟨hq,hg⟩ := mem_filter.mp hq
    obtain ⟨ha,hb,he,hn,hg'⟩ := mem_pairs.mp hq
    obtain ⟨hu,hv,h₁,_,h₂⟩ := short_props hD ha
    obtain ⟨hy,hz,_,h₃,h₄⟩ := short_props hD hb
    obtain ⟨hf,hg⟩ := Prod.mk.inj hg
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    simp only [gap] at hf hg h₁ h₂ h₃ h₄ he₁ he₂ hn hg' ⊢
    refine ⟨by omega, by omega, by omega, ?_, by simp [← hf,← hg,h₂,h₄]⟩
    rw [matched, ← hf, ← hg, h₂, h₄]
    exact ⟨hy,hu,hz,hv,he₁.symm,he₂.symm,fun e ey => hn (Prod.ext ey (by omega))⟩
  obtain ⟨q,hq⟩ := card_pos.mp (hM.trans_le hB)
  refine ⟨d,h,(hx q hq).1,(hx q hq).2.1,(hx q hq).2.2.1,
    B.image (fun q => (q.2.1,q.1.1)), ?_, ?_⟩
  · rw [card_image_iff.mpr]
    · exact hB
    intro a ha b hb e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact ((hx a ha).2.2.2.2).trans (by rw [e₁,e₂]; exact (hx b hb).2.2.2.2.symm)
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    exact (hx _ hq).2.2.2.1

end Erdos478
