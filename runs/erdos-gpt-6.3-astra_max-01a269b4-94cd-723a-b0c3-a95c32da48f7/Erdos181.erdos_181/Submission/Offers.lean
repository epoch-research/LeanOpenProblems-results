import Submission.Tickets

/-!
# Selecting from the offers

Take the offer of minimum stage, breaking ties by the ticket number.
The distribution on prescribed selections, in the absence of local
failures, admits a product upper bound.
-/

noncomputable section
namespace Erdos181.Palette
open Finset Law

variable {K M : ℕ} (p : Palette K)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (l : I → Fin M ↪ J)

def received (w : Seeds K I J) (i : I) : Finset (Fin M) :=
  {a | offers l w K (l i a) = some i}

omit [Fintype J] in
@[simp] lemma mem_received {w : Seeds K I J} {i : I} {a : Fin M} :
    a ∈ received l w i ↔ offers l w K (l i a) = some i := by simp [received]

def good (w : Seeds K I J) (i : I) :=
  (received l w i).Nonempty ∧ ∀ b, p.ok l w (l i b)

def ready (w : Seeds K I J) (i : I) (s : ℕ) :=
  ∀ a, (w.1 (l i a)).val < s → offers l w K (l i a) ≠ some i ∧ p.ok l w (l i a)

omit [Fintype J] in
lemma skip_of_idle (w : Seeds K I J) (i : I) (a : Fin M) (D : Finset (Fin K))
    (hok : w.1 (l i a) ∈ D → p.ok l w (l i a))
    (hm : w.1 (l i a) ∈ D → offers l w K (l i a) ≠ some i)
    (hi : w.1 (l i a) ∈ D → ∀ b, w.1 (l i b) < w.1 (l i a) →
      offers l w K (l i b) ≠ some i) :
    p.obey i (w.1 (l i a)) (prev l w (l i a)) (offers l w K (l i a)) (.skip D) := by
  intro h
  refine ⟨mem_filter.mpr ⟨mem_univ _, mem_map.mpr ⟨a,mem_univ _,rfl⟩, ?_⟩, hm h, hok h⟩
  intro b
  rw [offer_at]
  split
  · next he => exact hi h b he
  · exact nofun

def missed (s : ℕ) : Finset (Fin K) := {t | t.val < s}

omit [Fintype J] in
lemma skip_ready (s : ℕ) {w : Seeds K I J} {i : I} (h : p.ready l w i s) :
    p.fulfill l w i (fun _ ↦ .skip (missed s)) := by
  intro a
  exact skip_of_idle p l w i a _ (fun ha ↦ (h a (mem_filter.mp ha).2).2)
    (fun ha ↦ (h a (mem_filter.mp ha).2).1)
    (fun ha b hb ↦ (h b (lt_trans (show (w.1 (l i b)).val < _ from hb) (mem_filter.mp ha).2)).1)

lemma prob_ready (S : Finset I) (s : ℕ) (hc : ∀ t : Fin K, t.val < s → (#S:ℝ) * p.q t ≤ 1) :
    (p.law I J).P (fun w ↦ ∀ i ∈ S, p.ready l w i s) ≤
      ((1 - ∑ r ∈ missed s, p.hit r)^M)^#S := by
  let r : I → Fin M → Request K := fun _ _ ↦ .skip (missed s)
  have hr (g : I → Request K) (hg : ∀ i ∈ S, g i = .skip ∅ ∨ ∃ a, g i = r i a) :
      p.stage.E (p.charge S g) ≤ ∏ i ∈ S, p.price 1 (g i) := by
    let D : I → Finset (Fin K) := fun i ↦ match g i with
      | .hit _ => ∅
      | .skip t => t
    apply p.skip_avg S g D
    · intro i hi
      rcases hg i hi with h | ⟨a,h⟩ <;> simp [D, h, r]
    · intro t
      by_cases ht : t.val < s
      · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (p.nonneg t)).trans
          (hc t ht)
      · have he : S.filter (fun i ↦ t ∈ D i) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          obtain ⟨hi,hm⟩ := mem_filter.mp hi
          rcases hg i hi with h | ⟨a,h⟩ <;> simp [D,h,r,missed,ht] at hm
        rw [he]; simp
  exact (P_mono (fun w h i hi ↦ p.skip_ready l s (h i hi))).trans <|
    (p.fulfill_bound l S r hr).trans_eq (by simp [r, price])

variable [NeZero M]

def winner (w : Seeds K I J) (i : I) : Fin M :=
  if h : (received l w i).Nonempty then
    (exists_min_image _ (fun a ↦ toLex (w.1 (l i a),a)) h).choose
  else 0

omit [Fintype J] in
lemma winner_spec {w : Seeds K I J} {i : I} (h : (received l w i).Nonempty) :
    winner l w i ∈ received l w i ∧
    ∀ b ∈ received l w i, toLex (w.1 (l i (winner l w i)), winner l w i) ≤
      toLex (w.1 (l i b), b) := by
  rw [winner, dif_pos h]
  exact (exists_min_image _ (fun a ↦ toLex (w.1 (l i a),a)) h).choose_spec

omit [Fintype J] in
lemma win_obeys {w : Seeds K I J} {i : I} (h : p.good l w i) :
    p.fulfill l w i (want (winner l w i) (w.1 (l i (winner l w i)))) := by
  let a := winner l w i
  let s := w.1 (l i a)
  have he (b : Fin M) (h₁ : w.1 (l i b) ∈ earlier a s b) :
      offers l w K (l i b) ≠ some i := by
    intro hb
    have ht := (winner_spec l h.1).2 _ ((mem_received _).mpr hb)
    apply not_lt.mpr ht
    exact Prod.Lex.lt_iff.mpr (mem_filter.mp h₁).2
  intro b
  change p.obey _ _ _ _ (want a s b)
  rw [want]
  split
  · next e =>
    subst b
    exact ⟨rfl, (mem_received _).mp (winner_spec l h.1).1⟩
  · refine p.skip_of_idle l w i b _ (fun _ ↦ h.2 b) (he b) ?_
    intro hb u hu
    apply he u
    refine mem_filter.mpr ⟨mem_univ _,.inl ?_⟩
    rcases (mem_filter.mp hb).2 with ht | ⟨ht,_⟩
    · exact hu.trans ht
    · exact hu.trans_eq ht

omit [Fintype J] in
lemma injective {w : Seeds K I J} (h : ∀ i, p.good l w i) :
    Function.Injective (fun i ↦ l i (winner l w i)) := by
  intro i j hij
  have h₁ := (mem_received _).mp (winner_spec l (h i).1).1
  have h₂ := (mem_received _).mp (winner_spec l (h j).1).1
  dsimp only at hij
  rw [hij] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)

lemma winners (S : Finset I) (a : I → Fin M) {c d : ℝ}
    (hd : ∀ s, p.q s ≤ d) (hS : (#S:ℝ) * d < 1) (hc : 1 ≤ c * (1 - #S * d)) :
    (p.law I J).P (fun w ↦ ∀ i ∈ S, p.good l w i ∧ winner l w i = a i) ≤
      ∏ i ∈ S, c * p.nominal (a i) := by
  let e (f : S → Fin K) (w : Seeds K I J) := ∀ i : S,
    p.fulfill l w i (want (a i) (f i))
  have he (f : S → Fin K) : (p.law I J).P (e f) ≤ ∏ i : S, c * p.pr (a i) (f i) := by
    let f' : I → Fin K := fun i ↦ if h : i ∈ S then f ⟨i,h⟩ else Classical.choice
      (by by_contra! hh; have := p.stage.total; simp at this)
    let r (i) := want (a i) (f' i)
    refine le_trans ?_ ((p.fulfill_bound l S r
      (fun g _ ↦ p.avg S g hd hS hc)).trans_eq ?_)
    · apply P_mono
      intro w hw i hi
      simpa [r, f',hi] using hw ⟨i,hi⟩
    rw [prod_subtype S (p := fun i ↦ i ∈ S) (fun _ ↦ Iff.rfl)]
    exact prod_congr rfl fun i _ ↦ by simp only [r,f',dif_pos i.property, prod_price]
  calc
    _ ≤ (p.law I J).P (fun w ↦ ∃ f ∈ univ, e f w) := by
      apply P_mono
      intro w hw
      refine ⟨fun i ↦ w.1 (l i (a i)),mem_univ _,fun i ↦ ?_⟩
      have h := hw i i.property
      simpa only [h.2] using p.win_obeys l h.1
    _ ≤ _ := P_exists _ univ e
    _ ≤ ∑ f : S → Fin K, ∏ i : S, c * p.pr (a i) (f i) := sum_le_sum (fun f _ ↦ he f)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (i : S) t ↦ c * p.pr (a i) t)]
      simp only [nominal, ← mul_sum]
      exact (prod_subtype S (p := fun i ↦ i ∈ S) (fun _ ↦ Iff.rfl) (fun i ↦ c * p.nominal (a i))).symm

end Erdos181.Palette
