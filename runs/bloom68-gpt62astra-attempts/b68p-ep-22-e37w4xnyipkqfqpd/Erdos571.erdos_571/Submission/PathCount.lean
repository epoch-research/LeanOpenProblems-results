import Submission.Core

/-! Counting finite families of paths by restrictions to intervals. `Seq.get` pads
at the last position; all path conditions and counts only use genuine positions. -/
namespace E571.Route
open Function Finset SimpleGraph
noncomputable section

variable {α β γ W : Type}

def fiber (s : Finset α) (f : α → β) (b : β) : Finset α := by
  classical exact s.filter fun a => f a = b
@[simp] lemma mem_fiber {s : Finset α} {f : α → β} {a : α} {b : β} :
    a ∈ fiber s f b ↔ a ∈ s ∧ f a = b := by classical simp [fiber]

lemma fiber_mono {s t : Finset α} (h : s ⊆ t) (f : α → β) (b : β) :
    fiber s f b ⊆ fiber t f b := fun _ ha => mem_fiber.mpr ⟨h (mem_fiber.mp ha).1, (mem_fiber.mp ha).2⟩

lemma cards_by (s : Finset α) (t : Finset β) (f : α → β) (h : ∀ a ∈ s, f a ∈ t) :
    s.card = ∑ b ∈ t, (fiber s f b).card := by
  classical exact card_eq_sum_card_fiberwise h

lemma bound_by (s : Finset α) (t : Finset β) (f : α → β) (b : ℕ)
    (h : ∀ a ∈ s, f a ∈ t) (hc : ∀ z ∈ t, (fiber s f z).card ≤ b) :
    s.card ≤ t.card * b := by
  classical rw [cards_by s t f h]; simpa using sum_le_sum hc

lemma max_fiber (s : Finset α) (t : Finset β) (f : α → β) (h : ∀ a ∈ s, f a ∈ t)
    (ht : t.Nonempty) : ∃ z ∈ t, s.card ≤ t.card * (fiber s f z).card := by
  obtain ⟨z,hz,hh⟩ := t.exists_max_image (fun z => (fiber s f z).card) ht
  exact ⟨z,hz,bound_by _ _ _ _ h hh⟩

lemma cover_bound (s : Finset α) (t : Finset β) (g : β → Finset α) (b : ℕ)
    (h : ∀ a ∈ s, ∃ z ∈ t, a ∈ g z) (hc : ∀ z ∈ t, (g z).card ≤ b) : s.card ≤ t.card * b := by
  classical
  calc s.card ≤ (t.biUnion g).card := card_le_card (fun a ha => mem_biUnion.mpr (h a ha))
       _ ≤ ∑ z ∈ t, (g z).card := card_biUnion_le
       _ ≤ _ := by simpa using sum_le_sum hc

/-- A constant-stride segment of `j` edges has `j+1` positions. -/
abbrev Seq (W : Type) (j : ℕ) := Fin (j+1) → W
namespace Seq
variable {j l : ℕ}
def get (p : Seq W l) (i : ℕ) := p ⟨min i l, by omega⟩
@[simp] lemma get_val (p : Seq W l) (i : Fin (l+1)) : get p i.val = p i := by
  simp [get, Nat.min_eq_left (show i.val ≤ l by omega)]
lemma ext_get {p q : Seq W l} (h : ∀ i ≤ l, get p i = get q i) : p = q := by
  funext i; simpa using h (i : ℕ) (by omega)

def cut (a j : ℕ) (p : Seq W l) : Seq W j := fun i => get p (a + i.val)
lemma cut_get (p : Seq W l) (a : ℕ) {i j : ℕ} (hi : i ≤ j) :
    get (cut a j p) i = get p (a+i) := by simp [cut, get, Nat.min_eq_left hi]
@[simp] lemma cut_zero (p : Seq W l) (a j : ℕ) : get (cut a j p) 0 = get p a := by simp [cut_get]
@[simp] lemma cut_last (p : Seq W l) (a j : ℕ) : get (cut a j p) j = get p (a+j) := by simp [cut_get]
@[simp] lemma cut_all (p : Seq W l) : cut 0 l p = p := by funext i; simp [cut]
lemma cut_cut (p : Seq W l) (a : ℕ) {b i j : ℕ} (h : b+i ≤ j) :
    cut b i (cut a j p) = cut (a+b) i p := by
  funext t; simp only [cut, cut_get _ _ (show b+t.val ≤ j by omega), Nat.add_assoc]

def endpoints (p : Seq W j) := (get p 0, get p j)
def Walk (G : SimpleGraph W) (p : Seq W l) := ∀ i < l, G.Adj (get p i) (get p (i+1))
lemma Walk.cut {G : SimpleGraph W} {p : Seq W l} (h : Walk G p) {a j : ℕ} (ha : a+j ≤ l) :
    Walk G (cut a j p) := by
  intro i hi
  simpa only [cut_get _ _ hi.le, cut_get _ _ (show i+1 ≤ j by omega), Nat.add_assoc] using h (a+i) (by omega)

lemma split_inj (i : ℕ) (hi : i ≤ j) :
    Injective (fun p : Seq W j => (cut 0 i p, cut i (j-i) p)) := by
  intro p q h; apply ext_get; intro z hz
  by_cases hzi : z ≤ i
  · simpa only [cut_get _ _ hzi, zero_add] using congrArg (fun b => get b.1 z) h
  · have := congrArg (fun b => get b.2 (z-i)) h
    simpa only [cut_get _ _ (show z-i ≤ j-i by omega), show i+(z-i)=z by omega] using this

lemma ends_inj_short (hj : j ≤ 1) : Injective (endpoints (W := W) (j := j)) := by
  intro p q h; apply ext_get; intro i hi
  rcases (show i = 0 ∨ i = j by omega) with rfl|rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma cut_inj (p : Seq W l) (hp : Injective p) (a j : ℕ) (ha : a+j ≤ l) : Injective (cut a j p) := by
  intro u v h; apply Fin.ext
  have := congrArg Fin.val (hp h); simp only [Nat.min_eq_left (show a+u.val ≤ l by omega), Nat.min_eq_left (show a+v.val ≤ l by omega)] at this
  omega

/-- The number of extensions of one prescribed segment, even allowing walks. -/
lemma extensions [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ}
    (hd : ∀ w, G.degree w ≤ D) {l a j : ℕ} (ha : a+j ≤ l) (s : Finset (Seq W l))
    (hw : ∀ p ∈ s, Walk G p) (q : Seq W j) (hq : ∀ p ∈ s, cut a j p = q) :
    s.card ≤ D ^ (l-j) := by
  classical
  induction hn : l-j generalizing j a s with
  | zero =>
    have hj : j = l := by omega
    subst j; have : a = 0 := by omega
    subst a; simpa using (card_le_card (t := {q}) fun p hp => by simpa using hq p hp)
  | succ n ih =>
    by_cases h : a = 0
    · subst a
      have hj : j < l := by omega
      have he (p) (hp : p ∈ s) : get p j = get q j := by simpa using congrArg (get · j) (hq p hp)
      calc s.card ≤ (G.neighborFinset (get q j)).card * D^n := by
             apply bound_by _ _ (get · (j+1)); intro p hp; simp [← he p hp, hw p hp j hj]
             intro z hz
             apply (ih (a := 0) (j := j+1) (by omega) _ (fun p hp => hw p (mem_fiber.mp hp).1)
               (fun i => if i.val ≤ j then get q i.val else z) ?_ (by omega))
             intro p hp; obtain ⟨hp,hz'⟩ := mem_fiber.mp hp
             funext i; split_ifs with hi
             · simpa [cut_get _ _ hi, cut] using congrArg (get · i.val) (hq p hp)
             · have : i.val = j+1 := by omega
               simpa [cut, this] using hz'
           _ ≤ _ := by rw [card_neighborFinset_eq_degree, pow_succ']; gcongr; apply hd
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      have he (p) (hp : p ∈ s) : get p (a+1) = get q 0 := by simpa using congrArg (get · 0) (hq p hp)
      calc s.card ≤ (G.neighborFinset (get q 0)).card * D^n := by
             apply bound_by _ _ (get · a); intro p hp; simp [← he p hp, (hw p hp a (by omega)).symm]
             intro z hz
             apply (ih (a := a) (j := j+1) (by omega) _ (fun p hp => hw p (mem_fiber.mp hp).1)
               (fun i => if i.val = 0 then z else get q (i.val-1)) ?_ (by omega))
             intro p hp; obtain ⟨hp,hz'⟩ := mem_fiber.mp hp
             funext i; split_ifs with hi
             · simpa [cut, hi] using hz'
             · simpa [cut, cut_get _ _ (show i.val-1 ≤ j by omega), show a+1+(i.val-1)=a+i.val by omega]
                 using congrArg (get · (i.val-1)) (hq p hp)
           _ ≤ _ := by rw [card_neighborFinset_eq_degree, pow_succ']; gcongr; apply hd

end Seq
end
end E571.Route
