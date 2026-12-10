import Submission.Upper.BounceCount
import Submission.Upper.BouncePacking

/-! # Proper-light paths: fixed ends, internal hits and packings

Split at a specified internal position. Both pieces are wholly light and
their ordered pair determines the path. The bounds obtained recursively
use **only the cutoffs of the shorter lengths**.
-/

namespace Erdos571.Local.Bounce
open Finset SimpleGraph Batch

variable {V : Type} {G : SimpleGraph V} {j : ℕ}

/-- Light at each contiguous position in the indicated length range. -/
def LightTo (cut : ℕ → ℕ) (r : ℕ) (p : Segment G j) : Prop :=
  ∀ a d, 2 ≤ d → d ≤ r → a+d ≤ j → ¬RichEnds G d (cut d) (p.get a) (p.get (a+d))

theorem LightTo.mono {cut : ℕ → ℕ} {r r' : ℕ} {p : Segment G j}
    (h : LightTo cut r p) (le : r' ≤ r) : LightTo cut r' p :=
  fun a d hd hd' ha ↦ h a d hd (hd'.trans le) ha

theorem LightTo.slice {cut : ℕ → ℕ} {r a d : ℕ} {p : Segment G j}
    (h : LightTo cut r p) (hr : d ≤ r) (ha : a+d ≤ j) : LightTo cut d (p.slice a d ha) := by
  intro b i h2 hi hbi
  simpa only [Segment.get_slice _ (show b ≤ d by omega),Segment.get_slice _ hbi, Nat.add_assoc] using
    h (a+b) i h2 (hi.trans hr) (by omega)

/-- Uniform across host graphs, with no restrictions on their orders or degrees. -/
def Counts (cut : ℕ → ℕ) (m L : ℕ) : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {i : ℕ}, i ≤ m → ∀ (U : Finset (Segment G i)) (x y : V),
    (∀ p ∈ U, ends p = (x,y)) → (∀ p ∈ U, LightTo cut i p) → U.card ≤ L

open Classical in
/-- At specified ends a specified internal hit in one specified position. -/
theorem hit_le {cut : ℕ → ℕ} {L : ℕ} (bound : Counts cut (j-1) L)
    (U : Finset (Segment G j)) {x y : V} (fix : ∀ p ∈ U, ends p = (x,y))
    (light : ∀ p ∈ U, LightTo cut (j-1) p) {b : ℕ} (hb : 0<b) (hb' : b<j) (v : V) :
    (U.filter fun p ↦ p.get b = v).card ≤ L*L := by
  classical
  let F := U.filter fun p ↦ p.get b = v
  let f (p : Segment G j) := p.slice 0 b (by omega)
  let g (p : Segment G j) := p.slice b (j-b) (by omega)
  have hf : (F.image f).card ≤ L := by
    apply bound (by omega) _ x v
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hu,he⟩ := mem_filter.mp hp
      simpa [ends,f,he] using congrArg (fun e : V × V ↦ (e.1,v)) (fix p hu)
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (light p (mem_filter.mp hp).1).slice (by omega) _
  have hg : (F.image g).card ≤ L := by
    apply bound (by omega) _ v y
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hu,he⟩ := mem_filter.mp hp
      simpa [ends,g,he,Nat.add_sub_of_le hb'.le] using congrArg (fun e : V × V ↦ (v,e.2)) (fix p hu)
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (light p (mem_filter.mp hp).1).slice (by omega) _
  have emb : F.card ≤ ((F.image f) ×ˢ (F.image g)).card := by
    apply card_le_card_of_injOn (s := F) (t := F.image f ×ˢ F.image g) (fun p ↦ (f p,g p)) (fun p hp ↦ mem_product.mpr
      ⟨mem_image_of_mem f hp,mem_image_of_mem g hp⟩)
    intro p _ q _ eq
    apply segment_ext
    intro c hc
    by_cases h : c ≤ b
    · simpa [f,h] using congrArg (fun t ↦ t.1.get c) eq
    · simpa [g,show c-b ≤ j-b by omega,Nat.add_sub_of_le (show b ≤ c by omega)] using
        congrArg (fun t ↦ t.2.get (c-b)) eq
  rw [card_product] at emb
  exact emb.trans (Nat.mul_le_mul hf hg)

open Classical in
/-- At fixed ends, the paths hit anywhere internally by a forbidden set
cost at most its size times the number of positions times the split cost. -/
theorem hits_le {cut : ℕ → ℕ} {L : ℕ} (bound : Counts cut (j-1) L)
    (U : Finset (Segment G j)) {x y : V} (fix : ∀ p ∈ U, ends p = (x,y))
    (light : ∀ p ∈ U, LightTo cut (j-1) p) (T : Finset V) :
    (U.filter fun p ↦ ¬Avoid p T).card ≤ T.card * (j*(L*L)) := by
  classical
  let F (vb : V × ℕ) := U.filter fun p ↦ p.get vb.2 = vb.1
  let K := T ×ˢ Ioo 0 j
  have cover : (U.filter fun p ↦ ¬Avoid p T) ⊆ K.biUnion F := by
    intro p hp
    obtain ⟨hu,hit⟩ := mem_filter.mp hp
    simp only [Avoid,not_forall,exists_prop,not_not] at hit
    obtain ⟨b,hb,hb',hv⟩ := hit
    exact mem_biUnion.mpr ⟨(p.get b,b),mem_product.mpr ⟨hv,mem_Ioo.mpr ⟨hb,hb'⟩⟩,mem_filter.mpr ⟨hu,rfl⟩⟩
  have hc : K.card ≤ T.card * j := by
    rw [show K = T ×ˢ Ioo 0 j by rfl,card_product]
    apply Nat.mul_le_mul_left
    simp
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul _ _ _ fun vb hv ↦
    let h := mem_Ioo.mp (mem_product.mp hv).2
    hit_le bound U fix light h.1 h.2 vb.1).trans ((Nat.mul_le_mul_right _ hc).trans_eq (Nat.mul_assoc ..)))

/-- Greedy disjoint extraction in a subfamily. Nothing requires the raw-rich
witnesses which qualified its ends to belong to this subfamily. -/
theorem pack_proper {cut : ℕ → ℕ} {L S : ℕ} (bound : Counts cut (j-1) L)
    (U : Finset (Segment G j)) {x y : V} (fix : ∀ p ∈ U, ends p = (x,y))
    (light : ∀ p ∈ U, LightTo cut (j-1) p) (large : (j*S)*(j*(L*L)) < U.card) :
    Packed (fun p ↦ p ∈ U) S := by
  classical
  apply packed_of_avoid
  intro T hT
  by_contra! h
  have hbad := hits_le bound U fix light T
  rw [filter_eq_self.mpr h] at hbad
  exact large.not_ge (hbad.trans (Nat.mul_le_mul_right _ hT))

private lemma short_count (U : Finset (Segment G j)) {x y : V} (fix : ∀ p ∈ U, ends p = (x,y))
    (hj : j ≤ 1) : U.card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  apply segment_ext
  intro b hb
  have h := (fix p hp).trans (fix q hq).symm
  rcases (show b = 0 ∨ b = j by omega) with rfl | rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Recursive bounded multiplicity of fully light paths between fixed ends. -/
theorem counts_exist (cut : ℕ → ℕ) (m : ℕ) : ∃ L, Counts cut m L := by
  induction m with
  | zero => exact ⟨1,fun hi U _ _ fix _ ↦ short_count U fix (by omega)⟩
  | succ m ih =>
    obtain ⟨L,bd⟩ := ih
    let j := m+1
    let c := (j*cut j)*(j*(L*L))
    refine ⟨max (max L 1) c,?_⟩
    intro V G i hi U x y fix light
    by_cases h : i ≤ m
    · exact (bd h U x y fix light).trans ((le_max_left ..).trans (le_max_left ..))
    by_cases hs : i ≤ 1
    · exact (short_count U fix hs).trans ((le_max_right ..).trans (le_max_left ..))
    obtain rfl : i = m+1 := by omega
    apply le_trans _ (le_max_right ..)
    by_contra! large
    have core : Counts cut (m+1-1) L := by rw [Nat.add_sub_cancel]; exact @bd
    obtain ⟨f,hm,sep⟩ := pack_proper core U fix (fun p hp ↦ (light p hp).mono (by omega)) large
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt large)
    have rich : RichEnds G j (cut j) x y :=
      ⟨f,fun t ↦ ⟨congrArg Prod.fst (fix _ (hm t)),congrArg Prod.snd (fix _ (hm t))⟩,sep⟩
    have ban := light p hp 0 j (by dsimp [j]; omega) le_rfl (by simp [j])
    apply ban
    simpa only [zero_add,show p.get 0 = x from congrArg Prod.fst (fix p hp),
      show p.get j = y from congrArg Prod.snd (fix p hp)] using rich

end Erdos571.Local.Bounce
