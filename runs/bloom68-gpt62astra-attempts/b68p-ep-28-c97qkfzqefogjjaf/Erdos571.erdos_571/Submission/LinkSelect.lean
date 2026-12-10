import Submission.PathDefs

namespace E571.Linking
open Finset
open scoped Classical
noncomputable section

/-- Paths are read from one anchor to the other. -/
abbrev Long (W : Type) (k : ℕ) := Vec W (k+3)

def left {W k} (p : Long W k) : W := p 1
def right {W k} (p : Long W k) : W := p ⟨k+2, by omega⟩
def inside {W k} (p : Long W k) (j : Fin k) : W := p ⟨j.val+2, by have := j.isLt; omega⟩

/-- Prescribe the color at every position. For a fixed injection, overwriting
those positions and recording their old colors encodes an arbitrary coloring. -/
theorem color_positions {W I : Type} [Fintype W] [Fintype I] [Nonempty I]
    (s : Finset (I → W)) (hs : ∀ p ∈ s, Function.Injective p) :
    ∃ (c : W → I) (t : Finset (I → W)), t ⊆ s ∧ (∀ p ∈ t, ∀ i, c (p i) = i) ∧
      s.card ≤ Fintype.card (I → I) * t.card := by
  classical
  let good (p : I → W) (c : W → I) := ∀ i, c (p i) = i
  let cols : Finset (W → I) := univ
  let N := cols.card
  let Q := Fintype.card (I → I)
  have enc (p) (hp : p ∈ s) : N ≤ Q * (cols.filter (good p)).card := by
    let patch (c : W → I) : W → I := fun w => if h : ∃ i, p i = w then h.choose else c w
    have ok (c : W → I) : good p (patch c) := by
      intro i
      have h : ∃ j, p j = p i := ⟨i,rfl⟩
      simpa only [patch, dif_pos h] using hs p hp h.choose_spec
    let encode (c : W → I) : (I → I) × ↥(cols.filter (good p)) :=
      (c ∘ p, ⟨patch c, mem_filter.mpr ⟨mem_univ _, ok c⟩⟩)
    have hi : Function.Injective encode := by
      intro c d e; funext w
      by_cases h : ∃ i, p i = w
      · obtain ⟨i,rfl⟩ := h
        exact congrFun (congrArg Prod.fst e) i
      · have eq : patch c w = patch d w := congrArg (fun t => (t.2.val : W → I) w) e
        simpa only [patch, dif_neg h] using eq
    simpa only [Fintype.card_prod, Fintype.card_coe, N, cols, card_univ, Q] using
      Fintype.card_le_of_injective encode hi
  obtain ⟨c, _, hc⟩ := cols.exists_max_image (fun c => (s.filter (fun p => good p c)).card) univ_nonempty
  refine ⟨c, s.filter (fun p => good p c), filter_subset .., fun _ hp => (mem_filter.mp hp).2, ?_⟩
  change s.card ≤ Q * (s.filter (fun p => good p c)).card
  apply Nat.le_of_mul_le_mul_right (c := N) _ (card_pos.mpr (show cols.Nonempty from univ_nonempty))
  calc
    s.card * N = ∑ _p ∈ s, N := by simp
    _ ≤ ∑ p ∈ s, Q * (cols.filter (good p)).card := sum_le_sum enc
    _ = Q * ∑ d ∈ cols, (s.filter (fun p => good p d)).card := by
      rw [← mul_sum]; congr 1
      simp only [card_filter]; exact sum_comm
    _ ≤ Q * ∑ _d ∈ cols, (s.filter (fun p => good p c)).card := Nat.mul_le_mul_left _ (sum_le_sum hc)
    _ = _ := by simp [N]; ac_rfl

/-- A pin with multiplicity at most `B` can be made injective by recording
one label in `Fin (B+1)`. -/
private theorem label_fibers {α β : Type} (s : Finset α) (f : α → β) {B : ℕ}
    (h : ∀ y, (s.filter (fun p => f p = y)).card ≤ B) :
    ∃ label : α → Fin (B+1), ∀ p ∈ s, ∀ q ∈ s, f p = f q → label p = label q → p = q := by
  let fiber (y : β) := s.filter fun p => f p = y
  have emb (y : β) : Nonempty (↥(fiber y) ↪ Fin (B+1)) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_coe, Fintype.card_fin]; exact (h y).trans (by omega))
  let rank (y : β) (p : α) : Fin (B+1) := if hp : p ∈ fiber y then (emb y).some ⟨p,hp⟩ else 0
  refine ⟨fun p => rank (f p) p, ?_⟩
  intro p hp q hq he eq
  change rank (f p) p = rank (f q) q at eq
  have hp' : p ∈ fiber (f q) := mem_filter.mpr ⟨hp,he⟩
  have hq' : q ∈ fiber (f q) := mem_filter.mpr ⟨hq,rfl⟩
  rw [he] at eq
  simp only [rank,dif_pos hp',dif_pos hq'] at eq
  exact congrArg Subtype.val ((emb (f q)).some.injective eq)

/-- A position-colored family with one path per branch pair, and one path
per value at any fixed private position. -/
structure Reps (W : Type) (k : ℕ) where
  paths : Finset (Long W k)
  tint : W → Fin (k+4)
  tinted : ∀ p ∈ paths, ∀ i, tint (p i) = i
  pair_unique : Set.InjOn (fun p => (left p, right p)) (↑paths : Set (Long W k))
  inside_unique : ∀ j : Fin k, Set.InjOn (fun p => inside p j) (↑paths : Set (Long W k))

def loss (k B : ℕ) := (k+4)^(k+4) * ((B+1) * (B+1)^k)

/-- Simultaneously thin by all pin labels and by the averaged coloring.
After this, two private vertices at different positions cannot collide either. -/
theorem select_reps {W : Type} [Fintype W] {k B : ℕ} (s : Finset (Long W k))
    (hs : ∀ p ∈ s, Function.Injective p)
    (hpair : ∀ y : W × W, (s.filter (fun p => (left p, right p) = y)).card ≤ B)
    (hpin : ∀ (j : Fin k) y, (s.filter (fun p => inside p j = y)).card ≤ B) :
    ∃ R : Reps W k, R.paths ⊆ s ∧ s.card ≤ loss k B * R.paths.card := by
  classical
  obtain ⟨label, hl⟩ := label_fibers s (B := B) (fun p => (left p, right p)) (by
    intro y; convert! hpair y using 1; congr 1; ext p; simp only [mem_filter])
  choose tag ht using fun j => label_fibers s (B := B) (fun p => inside p j) (hpin j)
  let code (p : Long W k) : Fin (B+1) × (Fin k → Fin (B+1)) := (label p, fun j => tag j p)
  obtain ⟨c, colored, hcsub, hct, hcolor⟩ := color_positions s hs
  let bucket b := colored.filter (fun p => code p = b)
  obtain ⟨b, _, hb⟩ := univ.exists_max_image (fun b => (bucket b).card) univ_nonempty
  have hsize := card_le_mul_card_image_of_maps_to (s := colored) (f := code)
    (fun p _ => mem_univ (code p)) (bucket b).card hb
  have sub₁ : bucket b ⊆ colored := filter_subset ..
  have sub : bucket b ⊆ s := sub₁.trans hcsub
  have heq {p q} (hp : p ∈ bucket b) (hq : q ∈ bucket b) : code p = code q :=
    (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  let R : Reps W k := {
    paths := bucket b
    tint := c
    tinted := fun _ hp => hct _ (sub₁ hp)
    pair_unique := fun _ hp _ hq h => hl _ (sub hp) _ (sub hq) h (congrArg Prod.fst (heq hp hq))
    inside_unique := fun j _ hp _ hq h => ht j _ (sub hp) _ (sub hq) h (congrFun (congrArg Prod.snd (heq hp hq)) j) }
  refine ⟨R, sub, ?_⟩
  have hc' : s.card ≤ (k+4)^(k+4) * colored.card := by simpa using hcolor
  have hs' : colored.card ≤ ((B+1) * (B+1)^k) * (bucket b).card := by simpa [Nat.mul_comm] using hsize
  exact (hc'.trans (Nat.mul_le_mul_left _ hs')).trans_eq (by simp [loss, R, Nat.mul_assoc])

end
end E571.Linking
