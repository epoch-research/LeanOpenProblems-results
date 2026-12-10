import FormalConjecturesUtil

/-! # Short, midpoint-compatible integer lifts of a residue field

We use the closest point to the origin, breaking ties lexicographically. This gives
midpoint convexity even on the boundary of the Voronoi cell. A box on which the map
is injective gives an upper bound for the covering radius by Cauchy-Davenport.
-/

namespace Erdos66.BalancedLift

open Finset
open scoped Pointwise

abbrev Vec (e : ℕ) := Fin e → ℤ

def energy {e : ℕ} (v : Vec e) : ℤ := ∑ i, (v i)^2

lemma coord_sq_le {e : ℕ} (v : Vec e) (i : Fin e) : (v i)^2 ≤ energy v :=
  Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

lemma coord_abs_le_energy {e : ℕ} (v : Vec e) (i : Fin e) : |v i| ≤ energy v := by
  refine le_trans ?_ (coord_sq_le v i)
  rcases abs_choice (v i) with h | h <;> rw [h]
  · exact Int.le_self_sq _
  · have := Int.le_self_sq (-v i); simpa using this

/-- The tie-broken Voronoi condition. -/
def Preferred {e : ℕ} {G : Type*} [AddGroup G] (φ : Vec e →+ G) (x : Vec e) : Prop :=
  ∀ y, φ y = φ x → energy x ≤ energy y ∧ (energy x = energy y → toLex x ≤ toLex y)

lemma Preferred.eq_of_eq {e : ℕ} {G : Type*} [AddGroup G] {φ : Vec e →+ G} {x y : Vec e}
    (hx : Preferred φ x) (hy : Preferred φ y) (h : φ x = φ y) : x = y := by
  obtain ⟨h₁, h₃⟩ := hx y h.symm
  obtain ⟨h₂, h₄⟩ := hy x h
  exact toLex.injective (le_antisymm (h₃ (le_antisymm h₁ h₂)) (h₄ (le_antisymm h₂ h₁)))

lemma exists_preferred {e : ℕ} {G : Type*} [AddGroup G] (φ : Vec e →+ G) (w : Vec e) :
    ∃ x, φ x = φ w ∧ Preferred φ x := by
  classical
  let M := energy w
  let cube : Finset (Vec e) := Fintype.piFinset fun _ ↦ Icc (-M) M
  have hin (v : Vec e) (hv : energy v ≤ M) : v ∈ cube := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Icc.mpr (abs_le.mp ((coord_abs_le_energy v i).trans hv))
  let fiber := cube.filter (fun v ↦ φ v = φ w)
  have hw : w ∈ fiber := mem_filter.mpr ⟨hin _ le_rfl, rfl⟩
  obtain ⟨y, hy, hmin⟩ := fiber.exists_min_image energy ⟨w,hw⟩
  let closest := fiber.filter (fun z ↦ energy z = energy y)
  have hy' : y ∈ closest := mem_filter.mpr ⟨hy,rfl⟩
  obtain ⟨x, hx, hlex⟩ := closest.exists_min_image toLex ⟨y,hy'⟩
  have hxf := (mem_filter.mp hx).1
  have hxφ : φ x = φ w := (mem_filter.mp hxf).2
  have hxy : energy x = energy y := (mem_filter.mp hx).2
  have hxM : energy x ≤ M := hxy ▸ hmin w hw
  refine ⟨x,hxφ, fun z hz ↦ ?_⟩
  by_cases hzM : energy z ≤ M
  · have hzf : z ∈ fiber := mem_filter.mpr ⟨hin _ hzM,hz.trans hxφ⟩
    exact ⟨hxy ▸ hmin z hzf, fun hz' ↦ hlex _ (mem_filter.mpr ⟨hzf,hz'.symm.trans hxy⟩)⟩
  · have hlt := lt_of_le_of_lt hxM (lt_of_not_ge hzM)
    exact ⟨hlt.le, fun h ↦ False.elim (hlt.ne h)⟩

private lemma midpoint_energy_diff {e : ℕ} {x y z : Vec e} (h : x + y = z + z) (v : Vec e) :
    energy (x+v) - energy x + (energy (y+v) - energy y) =
      2 * (energy (z+v) - energy z) := by
  unfold energy
  simp only [Pi.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrFun h i
  change x i + y i = z i + z i at he
  linear_combination 2 * v i * he

lemma Preferred.midpoint {e : ℕ} {G : Type*} [AddGroup G] {φ : Vec e →+ G} {x y z : Vec e}
    (hx : Preferred φ x) (hy : Preferred φ y) (hm : x+y = z+z) : Preferred φ z := by
  intro u hφ
  let v := u - z
  have hv : φ v = 0 := by simp [v, hφ]
  have hxu := hx (x+v) (by simp [hv])
  have hyu := hy (y+v) (by simp [hv])
  have heq := midpoint_energy_diff hm v
  have hzu : z+v=u := by dsimp [v]; abel
  rw [hzu] at heq
  constructor
  · linarith [hxu.1,hyu.1]
  · intro he
    have hh : energy x = energy (x+v) := by linarith [hxu.1,hyu.1]
    have hxle := hxu.2 hh
    rw [toLex_add] at hxle
    have hp : 0 ≤ toLex v := by simpa using hxle
    rw [← hzu, toLex_add]
    exact le_add_of_nonneg_right hp

/-- The initial box on which injectivity is to be established. -/
def box (e B : ℕ) : Finset (Vec e) := Fintype.piFinset fun _ ↦ Icc 0 (B : ℤ)

@[simp] lemma mem_box {e B : ℕ} (x : Vec e) : x ∈ box e B ↔ ∀ i, 0 ≤ x i ∧ x i ≤ B := by
  simp [box]

@[simp] lemma card_box (e B : ℕ) : (box e B).card = (B+1)^e := by
  rw [box,Fintype.card_piFinset_const]
  simp [Int.card_Icc]

lemma exists_injective_box_of_separated {e p B : ℕ} (φ : Vec e →+ ZMod p)
    (h : ∀ v, φ v = 0 → (∀ i, |v i| ≤ B) → v = 0) : Set.InjOn φ (box e B : Set (Vec e)) := by
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  apply h _ (by simp [hxy])
  intro i
  have hx' := (mem_box x).mp hx i
  have hy' := (mem_box y).mp hy i
  rw [Pi.sub_apply,abs_le]; omega

private lemma iter_cauchy_davenport {p : ℕ} (hp : Nat.Prime p) {S : Finset (ZMod p)}
    (hzero : 0 ∈ S) (J : ℕ) : min p (J*(S.card-1)+1) ≤ (J • S).card := by
  have hS : S.Nonempty := ⟨0,hzero⟩
  have hpos := Finset.card_pos.mpr hS
  have horig (j : ℕ) : (0 : ZMod p) ∈ j • S := by
    exact Finset.zero_mem_nsmul hzero
  induction J with
  | zero => simp
  | succ j hj =>
    rw [succ_nsmul]
    apply le_trans ?_ (ZMod.cauchy_davenport hp ⟨0, horig _⟩ hS)
    rw [Nat.succ_mul]
    omega

/-- Full residues can be lifted to the `J`-fold sum of an injective box. -/
theorem bounded_lifts_of_box {e p B J : ℕ} (hp : Nat.Prime p) (φ : Vec e →+ ZMod p)
    (hinj : Set.InjOn φ (box e B : Set (Vec e))) (hlen : p ≤ J*((B+1)^e-1)+1) :
    ∀ a : ZMod p, ∃ x, φ x=a ∧ ∀ i, 0 ≤ x i ∧ x i ≤ (J : ℤ) * B := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let U := box e B
  let S := U.image φ
  have h0 : (0 : ZMod p) ∈ S := by
    exact mem_image.mpr ⟨0, by simp [U], map_zero φ⟩
  have hc : S.card = (B+1)^e := by rw [show S.card = U.card from card_image_of_injOn hinj, card_box]
  have hcard := iter_cauchy_davenport hp h0 J
  rw [hc,min_eq_left hlen] at hcard
  have hall : J • S = univ := by
    apply eq_univ_of_card
    rw [ZMod.card]
    exact le_antisymm (by simpa [ZMod.card] using (J • S).card_le_univ) hcard
  have aux (j : ℕ) (a : ZMod p) (ha : a ∈ j • S) :
      ∃ x, φ x=a ∧ ∀ i, 0 ≤ x i ∧ x i ≤ (j : ℤ) * B := by
    induction j generalizing a with
    | zero =>
      simp only [zero_nsmul, Finset.mem_zero] at ha
      subst a
      exact ⟨0, map_zero _, by simp⟩
    | succ j ih =>
      rw [succ_nsmul] at ha
      obtain ⟨b,hb,c,hc, rfl⟩ := mem_add.mp ha
      obtain ⟨v, hv, hv'⟩ := ih _ hb
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
      refine ⟨v+w, by simp [hv], fun i ↦ ?_⟩
      obtain ⟨h1,h2⟩ := hv' i
      obtain ⟨h3,h4⟩ := (mem_box w).mp hw i
      simp only [Pi.add_apply, Nat.cast_succ, add_mul,one_mul]
      exact ⟨add_nonneg h1 h3,add_le_add h2 h4⟩
  exact fun a ↦ aux _ _ (hall ▸ mem_univ _)

/-- An additive map injective on a sufficiently large origin box admits a short
right inverse whose image is closed under integral midpoints. -/
theorem exists_lift {e p B J : ℕ} (hp : Nat.Prime p) (φ : Vec e →+ ZMod p)
    (hinj : Set.InjOn φ (box e B : Set (Vec e))) (hlen : p ≤ J*((B+1)^e-1)+1) :
    ∃ lift : ZMod p → Vec e, (∀ a, φ (lift a)=a) ∧
      (∀ a i, |lift a i| ≤ (e:ℤ)*J*B) ∧
      ∀ a b z, lift a + lift b = z+z → lift (φ z) = z := by
  classical
  choose w hw hw' using bounded_lifts_of_box hp φ hinj hlen
  choose l hl hl' using fun a ↦ exists_preferred φ (w a)
  refine ⟨l, fun a ↦ (hl a).trans (hw a), fun a i ↦ ?_, fun a b z hab ↦ ?_⟩
  · let C : ℤ := J*B
    have hC : (0 : ℤ) ≤ C := by dsimp [C]; positivity
    have hsq : energy (w a) ≤ (e : ℤ)*C^2 := by
      calc
        energy (w a) ≤ ∑ _i : Fin e, C^2 :=
          sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hw' a k).1 (hw' a k).2 2
        _ = _ := by simp
    have hs := (coord_sq_le (l a) i).trans (((hl' a) (w a) (hl a).symm).1.trans hsq)
    rw [show (e:ℤ)*J*B=e*C by dsimp [C]; ring]
    have hm : (e:ℤ)*C^2 ≤ ((e:ℤ)*C)^2 := by
      calc
        _ ≤ (e:ℤ)^2*C^2 := mul_le_mul_of_nonneg_right (Int.le_self_sq _) (sq_nonneg C)
        _ = _ := (mul_pow ..).symm
    have hb : 0 ≤ (e:ℤ)*C := by positivity
    rw [← sq_le_sq₀ (abs_nonneg _) hb, sq_abs]
    exact hs.trans hm
  · apply Preferred.eq_of_eq (hl' _) ((hl' a).midpoint (hl' b) hab)
    exact (hl _).trans (hw _)

end Erdos66.BalancedLift
