import FormalConjecturesUtil

/-! # Bounded lattice representatives with integer-midpoint closure

For an additive quotient of `ℤ^d`, choose shortest representatives, with ties
broken by the lexicographic order. If the midpoint of two representatives is
integral, then it is itself the representative of its class.

For quotients of prime order, a lower bound on the size of a nonzero kernel
vector also gives a covering radius by Cauchy--Davenport.
-/

namespace Erdos66.LatticeLift

open Finset
open scoped Pointwise

variable {d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℤ

/-- Integer squared distance to the origin. -/
def energy (v : Vec d) : ℤ := ∑ i, v i ^ 2

lemma energy_nonneg (v : Vec d) : 0 ≤ energy v :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma sq_le_energy (v : Vec d) (i : Fin d) : v i ^ 2 ≤ energy v :=
  single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)

/-- Ordered by squared distance, then by lexicographic order on coordinates. -/
def cost (v : Vec d) : Lex (ℤ × Lex (Vec d)) := toLex (energy v, toLex v)

lemma cost_injective : Function.Injective (@cost d) := by
  intro u v huv
  exact congrArg (fun c : Lex (ℤ × Lex (Vec d)) => ofLex (ofLex c).2) huv

lemma cost_le {v w : Vec d} : cost v ≤ cost w ↔
    energy v < energy w ∨ energy v = energy w ∧ toLex v ≤ toLex w := by
  exact Prod.Lex.toLex_le_toLex

lemma energy_le_of_cost_le {v w : Vec d} (h : cost v ≤ cost w) : energy v ≤ energy w :=
  (cost_le.mp h).elim le_of_lt fun hh => hh.1.le

/-- Translation preserves the lexicographic comparison. -/
private lemma lex_move {u v : Vec d} (h : toLex u < toLex v) (b a : Vec d) (heq : u-v=b-a) :
    toLex b < toLex a := by
  rcases h with ⟨i,hi,hlt⟩
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    have e := congrFun heq j
    have hju : u j = v j := hi j hj
    change u j - v j = b j - a j at e
    change b j = a j
    omega
  · have e := congrFun heq i
    change u i - v i = b i - a i at e
    change u i < v i at hlt
    change b i < a i
    omega

private lemma energy_shift {v w m : Vec d} (h : v + w = m + m) (k : Vec d) :
    (energy (v + k) - energy v) + (energy (w + k) - energy w) =
    2 * (energy (m + k) - energy m) := by
  simp only [energy, Pi.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have e := congrFun h i
  change v i + w i = m i + m i at e
  linear_combination 2 * (k i) * e

/-- Shortest representatives form a midpoint-closed region. -/
lemma midpoint_minimal {G : Type*} [AddCommGroup G] (φ : Vec d →+ G)
    {v w m : Vec d} (hv : ∀ x, φ x = φ v → cost v ≤ cost x)
    (hw : ∀ x, φ x = φ w → cost w ≤ cost x) (h : v + w = m + m) :
    ∀ x, φ x = φ m → cost m ≤ cost x := by
  intro x hx
  let k := x - m
  have hk : φ k = 0 := by simp [k,hx]
  have hmk : m + k = x := by dsimp [k]; abel
  have hvk := hv (v + k) (by simp [hk])
  have hwk := hw (w + k) (by simp [hk])
  have hev := energy_le_of_cost_le hvk
  have hew := energy_le_of_cost_le hwk
  have hshift := energy_shift h k
  rw [hmk] at hshift
  apply cost_le.mpr
  by_cases hl : energy m < energy x
  · exact Or.inl hl
  · have hem : energy m = energy x := by omega
    refine Or.inr ⟨hem, ?_⟩
    have hev' : energy v = energy (v+k) := by omega
    have hxv : toLex v ≤ toLex (v+k) := by
      rcases cost_le.mp hvk with hc | hc
      · omega
      · exact hc.2
    by_contra! hlt
    exact hxv.not_gt (lex_move hlt (v+k) v (by dsimp [k]; abel))

/-- All lattice points with every coordinate between `-r` and `r`. -/
noncomputable def ball (d r : ℕ) : Finset (Vec d) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(r:ℤ)) (r:ℤ))

lemma mem_ball {r : ℕ} {v : Vec d} : v ∈ ball d r ↔ ∀ i, |v i| ≤ r := by
  simp only [ball,Fintype.mem_piFinset,Finset.mem_Icc, abs_le]

lemma energy_le_of_bound {S : ℕ} {v : Vec d} (h : ∀ i, |v i| ≤ S) :
    energy v ≤ d * (S : ℤ)^2 := by
  calc
    _ ≤ ∑ _ : Fin d, (S:ℤ)^2 := by
      apply sum_le_sum
      intro i _
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp

lemma bound_of_energy {S : ℕ} {v : Vec d} (h : energy v ≤ d * (S : ℤ)^2) :
    ∀ i, |v i| ≤ d * (S:ℤ) := by
  intro i
  have hd : (1:ℤ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hs : 0 ≤ (S:ℤ) ^ 2 := sq_nonneg _
  have hd' : (d:ℤ) ≤ d ^ (2:ℕ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0≤(d:ℤ) by positivity)]
  have hi := (sq_le_energy v i).trans h
  rw [←sq_abs] at hi
  nlinarith [mul_le_mul_of_nonneg_right hd' hs, abs_nonneg (v i),
    show (0:ℤ) ≤ d * S by positivity]

/-- Select representatives closed under all integer midpoints. -/
theorem exists_section {G : Type*} [AddCommGroup G] (φ : Vec d →+ G)
    (S : ℕ) (hcover : ∀ z, ∃ v, φ v = z ∧ ∀ i, |v i| ≤ S) :
    ∃ f : G → Vec d,
      (∀ z, φ (f z) = z) ∧
      (∀ z i, |f z i| ≤ d * (S:ℤ)) ∧
      (∀ a b m, f a + f b = m + m → f (φ m) = m) := by
  classical
  have exists_min (z : G) : ∃ v, φ v = z ∧ ∀ w, φ w = z → cost v ≤ cost w := by
    obtain ⟨u, huz, hbu⟩ := hcover z
    let s := (ball d (d * S)).filter (fun v => φ v = z)
    have heu := energy_le_of_bound hbu
    have hu : u ∈ s := mem_filter.mpr ⟨mem_ball.mpr (by exact_mod_cast bound_of_energy heu), huz⟩
    obtain ⟨v, hv, h⟩ := s.exists_min_image cost ⟨u, hu⟩
    refine ⟨v, (mem_filter.mp hv).2, fun w hw => ?_⟩
    by_cases h' : w ∈ s
    · exact h w h'
    · apply cost_le.mpr
      left
      have := (energy_le_of_cost_le (h u hu)).trans heu
      by_contra! h''
      exact h' (mem_filter.mpr ⟨mem_ball.mpr (by exact_mod_cast bound_of_energy (h''.trans this)), hw⟩)
  choose f hf hmin using exists_min
  refine ⟨f,hf,?_,?_⟩
  · intro z
    obtain ⟨u, huz, hbu⟩ := hcover z
    exact bound_of_energy ((energy_le_of_cost_le (hmin z u huz)).trans (energy_le_of_bound hbu))
  · intro a b m h
    have hm := midpoint_minimal φ (v:=f a) (w:=f b) (m:=m)
      (by simpa only [hf] using hmin a) (by simpa only [hf] using hmin b) h
    exact cost_injective (le_antisymm (hmin (φ m) m rfl) (hm (f (φ m)) (hf _)))

/-- Nonnegative lattice box of side length `r+1`. -/
noncomputable def box (d r : ℕ) : Finset (Vec d) :=
  Fintype.piFinset (fun _ => Finset.Icc (0:ℤ) (r:ℤ))

@[simp]
lemma mem_box {r : ℕ} {v : Vec d} : v ∈ box d r ↔ ∀ i, 0 ≤ v i ∧ v i ≤ r := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]

lemma card_box (d r : ℕ) : (box d r).card = (r + 1) ^ d := by
  simp [box,Int.card_Icc]

/-- No short kernel vector implies injectivity on the nonnegative lattice box. -/
lemma injOn_box {G : Type*} [AddCommGroup G] (φ : Vec d →+ G) (r : ℕ)
    (hk : ∀ v, φ v = 0 → (∀ i, |v i| ≤ r) → v = 0) :
    Set.InjOn φ (box d r) := by
  intro v hv w hw h
  have := hk (v - w) (by simpa [map_sub] using sub_eq_zero.mpr h) (by
    intro i
    have hb := mem_box.mp hv i
    have hb' := mem_box.mp hw i
    change |v i - w i| ≤ r
    exact abs_le.mpr ⟨by omega, by omega⟩)
  exact sub_eq_zero.mp this

private lemma box_nonempty (d r : ℕ) : (box d r).Nonempty :=
  ⟨0, mem_box.mpr fun i => by simp⟩

private lemma add_image_box_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (φ : Vec d →+ G) (T U : ℕ) :
    (box d T).image φ + (box d U).image φ ⊆ (box d (T+U)).image φ := by
  intro x hx
  obtain ⟨_, hv, _, hw, rfl⟩ := mem_add.mp hx
  obtain ⟨v,hvm,rfl⟩ := mem_image.mp hv
  obtain ⟨w,hwm,rfl⟩ := mem_image.mp hw
  refine mem_image.mpr ⟨v+w,mem_box.mpr (fun i => ?_),map_add φ _ _⟩
  have hv' := mem_box.mp hvm i
  have hw' := mem_box.mp hwm i
  simp only [Pi.add_apply, Nat.cast_add]
  omega

lemma box_image_growth {p : ℕ} (hp : Nat.Prime p) (φ : Vec d →+ ZMod p) (r n : ℕ) :
    min p (n * (((box d r).image φ).card - 1) + 1) ≤ ((box d (n*r)).image φ).card := by
  induction n with
  | zero =>
    simpa using (min_le_right p 1).trans
      (card_pos.mpr ((box_nonempty d 0).image φ))
  | succ n ih =>
    have hcs := ZMod.cauchy_davenport hp ((box_nonempty d (n*r)).image φ)
      ((box_nonempty d r).image φ)
    have hne : 0 < ((box d r).image φ).card := card_pos.mpr ((box_nonempty d r).image φ)
    rw [Nat.succ_mul, Nat.succ_mul]
    refine le_trans ?_ (hcs.trans (card_le_card (add_image_box_subset φ _ _)))
    omega

/-- An explicit elementary covering bound: inflate an injectively represented
box by a factor `k`; it covers all residues if its `k`-fold sum has size `p`. -/
theorem cover_of_no_short_kernel {p : ℕ} (hp : Nat.Prime p) (φ : Vec d →+ ZMod p)
    (r k : ℕ) (hk : ∀ v, φ v = 0 → (∀ i, |v i| ≤ r) → v = 0)
    (hsize : p ≤ k * ((r+1)^d - 1) + 1) :
    ∀ z, ∃ v, φ v = z ∧ ∀ i, |v i| ≤ k * (r:ℤ) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h := box_image_growth hp φ r k
  rw [card_image_of_injOn (injOn_box φ r hk), card_box, min_eq_left hsize] at h
  have hueq : (box d (k * r)).image φ = univ :=
    eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa [ZMod.card] using h))
  intro z
  have hz : z ∈ (box d (k * r)).image φ := by simp [hueq]
  obtain ⟨v,hv,e⟩ := mem_image.mp hz
  refine ⟨v,e,fun i => ?_⟩
  obtain ⟨hv0,hvb⟩ := mem_box.mp hv i
  rw [abs_of_nonneg hv0]
  exact_mod_cast hvb

/-- Combined bounded, midpoint-closed section for a cyclic prime quotient. -/
theorem exists_section_zmod {p : ℕ} (hp : Nat.Prime p) (φ : Vec d →+ ZMod p)
    (r k : ℕ) (hk : ∀ v, φ v = 0 → (∀ i, |v i| ≤ r) → v = 0)
    (hsize : p ≤ k * ((r+1)^d - 1) + 1) :
    ∃ f : ZMod p → Vec d,
      (∀ z, φ (f z) = z) ∧
      (∀ z i, |f z i| ≤ d * (k:ℤ) * r) ∧
      (∀ a b m, f a + f b = m + m → f (φ m) = m) := by
  obtain ⟨f,hf,hb,hm⟩ := exists_section φ (k*r)
    (by exact_mod_cast cover_of_no_short_kernel hp φ r k hk hsize)
  exact ⟨f,hf,by simpa [mul_assoc] using hb,hm⟩

end Erdos66.LatticeLift
