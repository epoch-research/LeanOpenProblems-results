import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Submission.Proof.MesoPackTable

/-! # Three physical pin lists and scale-independent secant data

Labels are physical pin positions, not line names. `Zoom.split` is a geometric
interface: it asks only for a nonconstant affine reading of each restriction,
not for budgets, thinning, or any recursive counting estimate.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical
abbrev Table := MesoPack.Table
abbrev Pt := ℂ × ℂ

structure Lists where
  a : Finset ℂ
  b : Finset ℂ
  c : Finset ℂ

def role (T : Table) (S : Finset ℂ) (i : Fin 3) := S.image (fun h => T.w h i)
def lists (T : Table) (S : Finset ℂ) : Lists := ⟨role T S 0, role T S 1, role T S 2⟩

def Lists.prod (L : Lists) : ℕ := L.a.card * L.b.card * L.c.card
def Lists.W (L : Lists) : ℝ := (L.prod : ℝ) ^ (2/3 : ℝ)
def Lists.N (L : Lists) : ℕ := max (max L.a.card L.b.card) L.c.card

theorem Lists.W_nonneg (L : Lists) : 0 ≤ L.W := Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem Lists.cube (L : Lists) : L.W^3 = (L.prod : ℝ)^2 := by
  rw [W, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num

def Lists.Sub (L K : Lists) : Prop := L.a ⊆ K.a ∧ L.b ⊆ K.b ∧ L.c ⊆ K.c

theorem Lists.W_mono {L K : Lists} (h : L.Sub K) : L.W ≤ K.W := by
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by norm_num)
  exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (card_le_card h.1) (card_le_card h.2.1)) (card_le_card h.2.2)

theorem lists_mono (T : Table) {S U : Finset ℂ} (hs : S ⊆ U) : (lists T S).Sub (lists T U) :=
  ⟨image_subset_image hs,image_subset_image hs,image_subset_image hs⟩

theorem role_mem (T : Table) {S : Finset ℂ} {h : ℂ} (hh : h ∈ S) (i : Fin 3) :
    T.w h i ∈ role T S i := mem_image_of_mem _ hh

theorem pair_cap (T : Table) {S : Finset ℂ} (hs : S ⊆ T.sites) {i j : Fin 3} (hn : i ≠ j)
    (p q : ℂ) : (S.filter (fun h => T.w h i = p ∧ T.w h j = q)).card ≤ 2 := by
  by_cases hp : p = q
  · suffices S.filter (fun h => T.w h i = p ∧ T.w h j = q) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr; intro h hh
    obtain ⟨hh,hi,hj⟩ := mem_filter.mp hh
    exact hn (T.distinct h (hs hh) (hi.trans (hp.trans hj.symm)))
  apply le_trans (card_le_card ?_) (T.sparse.pair p q hp)
  intro h hh; obtain ⟨hm,rfl,rfl⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨hs hm,mem_image_of_mem _ (mem_univ i),mem_image_of_mem _ (mem_univ j)⟩

theorem marks_pair (T : Table) {S : Finset ℂ} (hs : S ⊆ T.sites) {i j : Fin 3} (hn : i ≠ j) :
    (S.card : ℝ) ≤ 2 * (role T S i).card * (role T S j).card := by
  let U := role T S i ×ˢ role T S j
  let f := fun h => (T.w h i, T.w h j)
  have ht : Set.MapsTo f (S : Set ℂ) U := fun h hh => mem_product.mpr ⟨role_mem _ hh _,role_mem _ hh _⟩
  have h : S.card ≤ U.card * 2 := by
    rw [card_eq_sum_card_fiberwise ht]; apply le_trans (sum_le_sum (g := fun _ => 2) ?_) (by simp)
    intro z _; simpa [f,Prod.ext_iff] using pair_cap T hs hn z.1 z.2
  dsimp [U] at h; rw [card_product] at h
  exact_mod_cast (h.trans_eq (by ring))

theorem marks_le (T : Table) {S : Finset ℂ} (hs : S ⊆ T.sites) : (S.card : ℝ) ≤ 2*(lists T S).W := by
  have h := mul_le_mul (marks_pair T hs (i:=0) (j:=1) (by decide))
    (marks_pair T hs (i:=0) (j:=2) (by decide)) (by positivity) (by positivity)
  have h' := mul_le_mul h (marks_pair T hs (i:=1) (j:=2) (by decide)) (by positivity) (by positivity)
  have hw := (lists T S).W_nonneg
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow, Lists.cube]; push_cast [lists,Lists.prod]; nlinarith only [h']

/-- A positive potential density pays for the *square* of the largest actual list. -/
theorem balance (T : Table) {S : Finset ℂ} (hs : S ⊆ T.sites) {d : ℝ} (hd : 0 < d)
    (hm : d*(lists T S).W ≤ S.card) : d^2 * ((lists T S).N : ℝ)^2 ≤ 4*(lists T S).W := by
  let L := lists T S
  have bound : (S.card : ℝ)*L.N ≤ 2*L.prod := by
    have ab := marks_pair T hs (i:=0) (j:=1) (by decide)
    have ac := marks_pair T hs (i:=0) (j:=2) (by decide)
    have bc := marks_pair T hs (i:=1) (j:=2) (by decide)
    dsimp [L,lists,Lists.N,Lists.prod]; push_cast
    rcases le_total ((role T S 0).card : ℝ) (role T S 1).card with h|h <;> simp only [max_eq_right h,max_eq_left h]
    all_goals rw [max_def]; split <;> nlinarith only [mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg (role T S 2).card),mul_le_mul_of_nonneg_right ac (Nat.cast_nonneg (role T S 1).card),mul_le_mul_of_nonneg_right bc (Nat.cast_nonneg (role T S 0).card)]
  have h := (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg L.N)).trans bound
  have hw0 := (lists T S).W_nonneg
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  change d^2 * (L.N:ℝ)^2 ≤ 4*L.W
  by_cases hw : L.W = 0
  · have he : S = ∅ := by
      apply card_eq_zero.mp; have := marks_le T hs; change _ ≤ 2*L.W at this; rw [hw] at this; have hz : (S.card:ℝ) ≤ 0 := by simpa using this
      exact Nat.le_zero.mp (by exact_mod_cast hz)
    simp [L,he,lists,role,Lists.N,Lists.W,Lists.prod]
  have hpos := lt_of_le_of_ne L.W_nonneg (Ne.symm hw)
  apply le_of_mul_le_mul_right (a := L.W^2) _ (sq_pos_of_pos hpos)
  change (d*L.W*L.N)^2 ≤ (2*(L.prod:ℝ))^2 at h2
  nlinarith only [h2,L.cube]

structure Slopes where
  s : ℂ → ℂ
  t : ℂ → ℂ
structure Frame where
  i : ℂ → ℂ
  j : ℂ → ℂ
  v : ℂ → ℂ

def Slopes.A (l : Slopes) (F : Frame) (a x : ℂ) := l.s a*x + F.i a
def Slopes.B (l : Slopes) (F : Frame) (b x : ℂ) := l.t b*x + F.j b

def Reads (T : Table) (S : Finset ℂ) (l : Slopes) (F : Frame) (z : ℂ → Pt) : Prop :=
  ∀ h ∈ S, (z h).2 = l.A F (T.w h 0) (z h).1 ∧
    (z h).2 = l.B F (T.w h 1) (z h).1 ∧ (z h).1 = F.v (T.w h 2)

/-- The external physical theorem, **only** for distinct auxiliary sites.
The pin functions are entirely arbitrary, including constants and repeated lines. -/
def StaticChart : Prop := ∀ e : ℝ, 0 < e → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T : Table,
  T.pins.card ≤ n → ∀ (l : Slopes) (F : Frame) (z : ℂ → Pt),
  Reads T T.sites l F z → Set.InjOn z T.sites → (T.sites.card : ℝ) ≤ e*n^2

structure Zoom where
  T : Table
  l : Slopes
  transverse : ∀ h ∈ T.sites, l.s (T.w h 0) ≠ l.t (T.w h 1)
  split : ∀ S ⊆ T.sites, 1 < S.card → ∃ F z, Reads T S l F z ∧ 1 < (S.image z).card

def Zoom.cut (Z : Zoom) (S : Finset ℂ) (hs : S ⊆ Z.T.sites) : Zoom where
  T := Z.T.restrict S hs
  l := Z.l
  transverse h hh := Z.transverse h (hs hh)
  split U hu := Z.split U (hu.trans hs)

abbrev Zoom.L (Z : Zoom) := lists Z.T Z.T.sites
abbrev Zoom.W (Z : Zoom) := Z.L.W
abbrev Zoom.m (Z : Zoom) : ℝ := Z.T.sites.card
end
end SecantZoom
