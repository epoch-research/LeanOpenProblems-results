import Submission.E571.Interfaces

/-! Intrinsic good paths. Admissibility tests every positive shorter contiguous
piece; the multiplicity test counts *only* paths passing that admissibility test. -/
namespace E571.Light
open Finset SimpleGraph Function
variable {V : Type} [Fintype V] (G : SimpleGraph V) (f : ℕ → ℕ)

open scoped Classical in
private noncomputable def admFrom (i : ℕ) (g : ∀ l, l < i → Finset (PathN G l)) : Finset (PathN G i) :=
  univ.filter fun p => ∀ a l (h : a+l ≤ i) (_ : 0 < l) (hl : l < i), p.sub a l h ∈ g l hl

open scoped Classical in
noncomputable def good (i : ℕ) : Finset (PathN G i) :=
  let A := admFrom G i (fun l _ => good l)
  A \ PathN.heavy A (f i)
termination_by i

noncomputable def adm (i : ℕ) := admFrom G i fun l _ => good G f l
noncomputable def bad (i : ℕ) := PathN.heavy (adm G f i) (f i)

open scoped Classical in
lemma good_eq (i : ℕ) : good G f i = adm G f i \ bad G f i := by
  rw [good]; rfl

lemma mem_adm {i : ℕ} (p : PathN G i) : p ∈ adm G f i ↔
    ∀ a l (h : a+l ≤ i), 0 < l → l < i → p.sub a l h ∈ good G f l := by
  classical simp [adm,admFrom]

lemma good_fiber (i : ℕ) (x y : V) : (PathN.fiber (good G f i) x y).card ≤ f i := by
  classical
  let T := PathN.fiber (good G f i) x y
  by_cases hn : T.Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨hm,hx,hy⟩ := mem_filter.mp (show p ∈ PathN.fiber (good G f i) x y from hp)
    rw [good_eq] at hm
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hm
    have hcard : (PathN.fiber (adm G f i) x y).card ≤ f i := by
      by_contra! h
      exact hb (mem_filter.mpr ⟨ha,by simpa [hx,hy] using h⟩)
    apply le_trans (card_le_card ?_) hcard
    intro q hq; obtain ⟨hg,he⟩ := mem_filter.mp hq
    rw [good_eq] at hg; exact mem_filter.mpr ⟨(mem_sdiff.mp hg).1,he⟩
  · change T.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hn]

lemma adm_bound (hf : Monotone f) (i : ℕ) : PathN.PieceBound (adm G f i) (f (i-1)) := by
  classical
  intro a l h hl hi x y
  refine (card_le_card ?_).trans ((good_fiber G f l x y).trans (hf (by omega)))
  intro q hq; obtain ⟨hp,he⟩ := mem_filter.mp hq
  obtain ⟨p,hpa,rfl⟩ := mem_image.mp hp
  exact mem_filter.mpr ⟨(mem_adm G f p).mp hpa a l h hl hi,he⟩

lemma edge_good (hf : 1 ≤ f 1) (p : PathN G 1) : p ∈ good G f 1 := by
  classical
  have ha : p ∈ adm G f 1 := (mem_adm ..).mpr (by intros; omega)
  have he : (PathN.fiber (adm G f 1) p.start p.finish).card ≤ 1 := by
    apply card_le_one.mpr; intro q hq r hr
    obtain ⟨_,hs,ht⟩ := mem_filter.mp hq
    obtain ⟨_,hs',ht'⟩ := mem_filter.mp hr
    apply PathN.ext; funext t; fin_cases t
    · exact hs.trans hs'.symm
    · exact ht.trans ht'.symm
  rw [good_eq]; apply mem_sdiff.mpr; refine ⟨ha, fun h => ?_⟩
  exact (not_lt_of_ge (he.trans hf)) (mem_filter.mp h).2

omit [Fintype V] in
lemma sub_sub {N : ℕ} (p : PathN G N) (a l b i : ℕ) (h : a+l ≤ N) (h' : b+i ≤ l) :
    (p.sub a l h).sub b i h' = p.sub (a+b) i (by omega) := by
  apply PathN.ext; funext t; simp [PathN.sub,Nat.add_assoc]

/-- If any required piece fails, there is a minimal failing piece; all its
proper pieces are good and so it is in an admissible heavy fiber. -/
lemma all_good_of_no_bad {N k : ℕ} (p : PathN G N) (hf : 1 ≤ f 1)
    (h : ∀ a i (hi : a+i ≤ N), 2 ≤ i → i ≤ k → p.sub a i hi ∉ bad G f i) :
    ∀ i, ∀ a (hi : a+i ≤ N), 0 < i → i ≤ k → p.sub a i hi ∈ good G f i := by
  classical
  intro i; induction i using Nat.strong_induction_on with
  | h i ih =>
    intro a hi h0 hk
    by_cases h1 : i = 1
    · subst i; exact edge_good G f hf _
    rw [good_eq]; apply mem_sdiff.mpr; refine ⟨?_,h a i hi (by omega) hk⟩
    apply (mem_adm ..).mpr; intro b l hbl hl hli
    rw [sub_sub]; exact ih l hli (a+b) (by omega) hl (by omega)

/-- Thresholds are fixed for a whole length range before a host is supplied. -/
def Rare (P : Pattern) (k m i B F D₀ : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    D₀ ≤ D → (∀ x, G.degree x ≤ D) → ¬ Nonempty (Layout P k G) →
    ∀ S : Finset (PathN G i), PathN.PieceBound S B → m * (PathN.heavy S F).card < Fintype.card V * D^i

lemma thresholds {P : Pattern} {k m : ℕ} (hh : HeavyStep P k) (hm : 1 ≤ m) :
    ∃ (f : ℕ → ℕ) (D₀ : ℕ), Monotone f ∧ f 1 = 1 ∧
      ∀ i, 2 ≤ i → i ≤ k → Rare P k m i (f (i-1)) (f i) D₀ := by
  suffices h : ∀ t, t ≤ k → ∃ (f : ℕ → ℕ) (D₀ : ℕ), Monotone f ∧ f 1 = 1 ∧
      ∀ i, 2 ≤ i → i ≤ t → Rare P k m i (f (i-1)) (f i) D₀ from h k le_rfl
  intro t; induction t with
  | zero => exact fun _ => ⟨fun _ => 1,0,monotone_const,rfl,by intros; omega⟩
  | succ t ih =>
    intro ht
    by_cases h0 : t = 0
    · subst t; exact ⟨fun _ => 1,0,monotone_const,rfl,by intros; omega⟩
    obtain ⟨f,d,hf,h1,steps⟩ := ih (by omega)
    have hB : 1 ≤ f t := h1 ▸ hf (by omega : 1 ≤ t)
    obtain ⟨F,hF,d',hstep⟩ := hh (t+1) (by omega) ht (f t) m hB hm
    let g := fun j => if j ≤ t then f j else F
    refine ⟨g,max d d',?_,by simpa [g,show 1 ≤ t by omega] using h1,?_⟩
    · intro a b hab; dsimp [g]; split_ifs with h h' h'
      · exact hf hab
      · exact (hf h).trans hF
      · omega
      · rfl
    · intro i hi hi'
      by_cases hil : i ≤ t
      · simp only [g,if_pos hil,if_pos (show i-1 ≤ t by omega)]
        intro V _ _ G _ D hD hd hn S hs
        exact steps i hi hil V G D (le_trans (le_max_left ..) hD) hd hn S hs
      · obtain rfl : i = t+1 := by omega
        simp only [g, Nat.add_sub_cancel, if_pos le_rfl, if_neg (show ¬t+1 ≤ t by omega)]
        intro V _ _ G _ D hD hd hn S hs
        exact lt_of_not_ge fun he => hn (hstep V G D ((le_max_right ..).trans hD) hd S hs he)

end E571.Light
