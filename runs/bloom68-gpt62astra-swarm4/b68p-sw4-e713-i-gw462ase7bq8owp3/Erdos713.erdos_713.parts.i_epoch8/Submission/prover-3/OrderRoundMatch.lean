import Submission.OrderAPI

/-! ## Short words acting by partial matches on the separated set -/

namespace Cap713.OrderRound
open Equiv Finset
open scoped Classical
noncomputable section

/-- Number of points satisfying a predicate in a finite type. -/
def cnt {α : Type*} [Fintype α] (p : α → Prop) : ℕ := (univ.filter p).card

theorem cnt_perm {α : Type*} [Fintype α] (σ : Perm α) (p : α → Prop) :
    cnt (fun x => p (σ x)) = cnt p := by
  apply Finset.card_equiv σ
  simp

theorem cnt_mono {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ x, p x → q x) :
    cnt p ≤ cnt q :=
  card_le_card (monotone_filter_right _ (fun x _ => h x))

theorem cnt_or {α : Type*} [Fintype α] (p q : α → Prop) :
    cnt (fun x => p x ∨ q x) ≤ cnt p + cnt q := by
  unfold cnt
  refine (card_le_card ?_).trans (card_union_le (univ.filter p) (univ.filter q))
  intro x hx
  simpa using hx

theorem cnt_add_not {α : Type*} [Fintype α] (p : α → Prop) :
    cnt p + cnt (fun x => ¬p x) = Fintype.card α := by
  exact @card_filter_add_card_filter_not α univ p (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _)

theorem exists_not_of_cnt_lt {α : Type*} [Fintype α] {p : α → Prop}
    (h : cnt p < Fintype.card α) : ∃ x, ¬p x := by
  by_contra! hn
  simp [cnt, hn] at h

theorem cnt_attached {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    cnt (fun x : S => p x.val) = (S.filter p).card := by
  unfold cnt
  calc
    _ = (S.attach.filter (fun x : S => p x.val)).card :=
      congrArg Finset.card (filter_congr_decidable S.attach _ (fun _ => Classical.propDecidable _))
    _ = _ := by rw [filter_attach p S, card_map, card_attach]

abbrev P (w : ℕ) := Perm (Fin w)

/-- Hamming error in thousandths, keeping all inequalities integral. -/
def d {w : ℕ} (a b : P w) : ℕ := 1000 * pd a b

variable {w : ℕ}

theorem d_self (x : P w) : d x x = 0 := by simp [d, pd]

theorem d_sym (x y : P w) : d x y = d y x := by
  unfold d pd
  rw [hammingDist_comm]

theorem d_tri (x y z : P w) : d x z ≤ d x y + d y z := by
  simpa only [d, pd, Nat.mul_add] using
    Nat.mul_le_mul_left 1000 (hammingDist_triangle (⇑x) (⇑y) (⇑z))

theorem d_left (a x y : P w) : d (a*x) (a*y) = d x y := by
  exact congrArg (1000 * ·) (hammingDist_comp (fun _ : Fin w => (⇑a)) (fun _ => a.injective))

theorem d_right (x y a : P w) : d (x*a) (y*a) = d x y := by
  apply congrArg (1000 * ·)
  unfold pd hammingDist
  apply Finset.card_equiv a
  intro i
  exact ⟨fun h => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp h).2⟩,
    fun h => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp h).2⟩⟩

theorem d_mul (a b c e : P w) : d (a*b) (c*e) ≤ d a c + d b e := by
  simpa only [d_left, d_right] using d_tri (a*b) (c*b) (c*e)

theorem d_invAct (x s t : P w) : d (x⁻¹ * t) s = d (x*s) t := by
  rw [← d_left x, mul_inv_cancel_left, d_sym]

theorem d_div (x s t : P w) : d x (t*s⁻¹) = d (x*s) t := by
  rw [← d_right _ _ s, inv_mul_cancel_right]

variable (D : RoundData w)

theorem scaled_sep {a b : P w} (ha : a ∈ D.S) (hb : b ∈ D.S) (hab : a ≠ b) :
    900*w ≤ d a b := by
  have h := D.sep ha hb hab
  unfold d
  omega

theorem card_S_big : 999*w ≤ 1000*D.S.card :=
  D.big.trans (Nat.mul_le_mul_left _ (card_le_card D.sub))

theorem cnt_out_B : 1000 * cnt (fun s : D.S => s.val ∉ D.B) ≤ w := by
  have he : cnt (fun s : D.S => s.val ∈ D.B) = D.B.card := by
    rw [cnt_attached, filter_mem_eq_inter, inter_eq_right.mpr D.sub]
  have hh := cnt_add_not (fun s : D.S => s.val ∈ D.B)
  rw [he, Fintype.card_coe] at hh
  have := D.big
  have := D.small
  omega

/-- A permutation of the input alphabet models left multiplication by `g`:
except on at most `n*w/1000` inputs its Hamming error is at most `n*w/1000`. -/
def Matches (n : ℕ) (g : P w) : Prop :=
  ∃ σ : Perm (↥D.S), 1000 * cnt (fun s : D.S => n*w < d (g*s.val) (σ s).val) ≤ n*w

variable {D}

theorem matches_B (hw : 0 < w) {b : P w} (hb : b ∈ D.B) : Matches D 1 b := by
  let p : P w → Prop := fun s => ∃ t ∈ D.S, d (b*s) t ≤ w
  let A := {s : ↥D.S // p s.val}
  have cho (a : A) : ∃ t : D.S, d (b*a.val.val) t.val ≤ w := by
    obtain ⟨t, ht, h⟩ := a.property
    exact ⟨⟨t, ht⟩, h⟩
  choose f hf using cho
  have inj : Function.Injective f := by
    intro a c e
    by_contra hac
    have ne : a.val.val ≠ c.val.val := fun h => hac (Subtype.ext (Subtype.ext h))
    have h₀ := scaled_sep D a.val.property c.val.property ne
    have ht := d_tri (b*a.val.val) (f a).val (b*c.val.val)
    rw [d_left, d_sym (f a).val, e] at ht
    have h₁ := hf a
    rw [e] at h₁
    have h₂ := hf c
    omega
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair (fun a : A => a.val) f Subtype.val_injective inj
  refine ⟨σ, ?_⟩
  simp only [one_mul]
  have hle : cnt (fun s : D.S => w < d (b*s.val) (σ s).val) ≤
      cnt (fun s : D.S => ¬p s.val) := by
    apply cnt_mono
    intro s h hp
    have eq := hσ ⟨s, hp⟩
    change σ s = f ⟨s, hp⟩ at eq
    rw [eq] at h
    exact (hf ⟨s, hp⟩).not_gt h
  have hs := cnt_add_not (fun s : D.S => p s.val)
  rw [cnt_attached, Fintype.card_coe] at hs
  have hg : 999 * D.S.card ≤ 1000 * (D.S.filter p).card := D.matched b hb
  have := D.small
  omega

theorem Matches.inv {n : ℕ} {g : P w} (h : Matches D n g) : Matches D n g⁻¹ := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  rw [← cnt_perm σ]
  simp_rw [d_invAct]
  simpa only [Perm.inv_def, Equiv.symm_apply_apply] using hσ

theorem Matches.mul {n m : ℕ} {g h : P w} (hg : Matches D n g) (hh : Matches D m h) :
    Matches D (n+m) (g*h) := by
  obtain ⟨σ, hσ⟩ := hg
  obtain ⟨τ, hτ⟩ := hh
  refine ⟨σ*τ, ?_⟩
  let p (s : D.S) := n*w < d (g*s.val) (σ s).val
  let q (s : D.S) := m*w < d (h*s.val) (τ s).val
  have hm : cnt (fun s : D.S => (n+m)*w < d ((g*h)*s.val) ((σ*τ) s).val) ≤
      cnt (fun s : D.S => p (τ s) ∨ q s) := by
    apply cnt_mono
    intro s hs
    by_contra! hn
    obtain ⟨hn₁, hn₂⟩ := hn
    change ¬n*w < d (g*(τ s).val) (σ (τ s)).val at hn₁
    change ¬m*w < d (h*s.val) (τ s).val at hn₂
    have ht := d_tri (g*(h*s.val)) (g*(τ s).val) (σ (τ s)).val
    rw [d_left] at ht
    rw [add_mul, mul_assoc] at hs
    change n*w + m*w < d (g*(h*s.val)) (σ (τ s)).val at hs
    omega
  have hc := cnt_or (fun s : D.S => p (τ s)) q
  rw [cnt_perm] at hc
  change 1000 * cnt p ≤ n*w at hσ
  change 1000 * cnt q ≤ m*w at hτ
  rw [add_mul] at hm ⊢
  omega

/-- A length-two word, presented as a quotient of two elements of `B`. -/
abbrev Pair (D : RoundData w) := (↥D.B) × (↥D.B)

def val (a : Pair D) : P w := a.1.val * a.2.val⁻¹

theorem matches_pair (hw : 0 < w) (a : Pair D) : Matches D 2 (val a) :=
  (matches_B hw a.1.property).mul (matches_B hw a.2.property).inv

/-- A short word which matches `S` also matches some pair of elements of `B`. -/
theorem exists_pair_near (hw : 0 < w) {n : ℕ} (hn : n ≤ 4) {g : P w}
    (h : Matches D n g) : ∃ a : Pair D, d g (val a) ≤ n*w := by
  obtain ⟨σ, hσ⟩ := h
  let p (s : D.S) := s.val ∉ D.B
  let q (s : D.S) := n*w < d (g*s.val) (σ s).val
  have hp : 1000 * cnt p ≤ w := cnt_out_B D
  have hq : 1000 * cnt q ≤ n*w := hσ
  have h₁ := cnt_or p (fun s : D.S => p (σ s))
  rw [cnt_perm] at h₁
  have h₂ := cnt_or (fun s : D.S => p s ∨ p (σ s)) q
  have h₃ := Nat.mul_le_mul_right w hn
  have hh := card_S_big D
  obtain ⟨s, hs⟩ := exists_not_of_cnt_lt (p := fun s : D.S => (p s ∨ p (σ s)) ∨ q s)
    (by rw [Fintype.card_coe]; omega)
  simp only [p, q, not_or, not_not, not_lt] at hs
  exact ⟨(⟨(σ s).val, hs.1.2⟩, ⟨s.val, hs.1.1⟩), by simpa only [val, d_div] using hs.2⟩

/-- The gap: if two length-two words are moderately close, they are very close. -/
theorem pair_gap (hw : 0 < w) (a b : Pair D) (hab : d (val a) (val b) ≤ 500*w) :
    d (val a) (val b) ≤ 4*w := by
  obtain ⟨σ, hσ⟩ := matches_pair hw a
  obtain ⟨τ, hτ⟩ := matches_pair hw b
  let p (s : D.S) := 2*w < d (val a*s.val) (σ s).val
  let q (s : D.S) := 2*w < d (val b*s.val) (τ s).val
  have hp : 1000 * cnt p ≤ 2*w := hσ
  have hq : 1000 * cnt q ≤ 2*w := hτ
  have hh := card_S_big D
  have hu := cnt_or p q
  obtain ⟨s, hs⟩ := exists_not_of_cnt_lt (p := fun s : D.S => p s ∨ q s)
    (by rw [Fintype.card_coe]; omega)
  simp only [p, q, not_or, not_lt] at hs
  obtain ⟨ha, hb⟩ := hs
  have eq : (σ s).val = (τ s).val := by
    by_contra hne
    have hsep := scaled_sep D (σ s).property (τ s).property hne
    have h₁ := d_tri (σ s).val (val a*s.val) (val b*s.val)
    rw [d_sym (σ s).val (val a*s.val), d_right] at h₁
    have h₂ := d_tri (σ s).val (val b*s.val) (τ s).val
    omega
  have ht := d_tri (val a*s.val) (σ s).val (val b*s.val)
  rw [d_right, eq, d_sym (τ s).val] at ht
  rw [eq] at ha
  omega

end
end Cap713.OrderRound
