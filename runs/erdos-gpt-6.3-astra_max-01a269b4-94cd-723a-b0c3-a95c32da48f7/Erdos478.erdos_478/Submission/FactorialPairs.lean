import Submission.Projection
import Submission.Blocks

/-!
# Projecting repeated pairs of factorial values

For short pairs starting at `u,y` with the same labels, allow any left extension of
length `i` to `x = u-i` and a right extension of length `k` to `y+k` in the set under
study. The projection consists of `x` and the ratio of the two extreme factorials.
-/
namespace Erdos478
noncomputable section
open Finset
variable {K : Type*} [Field K] {p D N L d h u y i k : ℕ} {A S : Finset ℕ}

/-- The factorial value in the convention of the problem. -/
def value (p n : ℕ) := n.factorial % p

/-- The factorial value after passing to a field of characteristic `p`. -/
def fac (K : Type*) [Field K] (n : ℕ) : K := n.factorial

lemma fac_add (u k : ℕ) : fac K (u+k) = fac K u * rise k (u:K) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : fac K (u+k.succ) = (↑(u+k)+1 : K) * fac K (u+k) := by
      simp only [Nat.add_succ, fac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [hs, ih, rise_succ, Nat.cast_add]
    ring

lemma fac_mod [CharP K p] (n : ℕ) : fac K n = value p n := CharP.cast_eq_mod K p n.factorial

lemma fac_ne_zero [CharP K p] (hp : p.Prime) (hu : u < p) : fac K u ≠ 0 := by
  rw [fac, Ne, CharP.cast_eq_zero_iff K p, hp.dvd_factorial]
  exact not_le_of_gt hu

lemma match_curve [CharP K p] (hp : p.Prime) (hu : u < p) (hy : y < p) (hi : i ≤ u)
    (he : value p u = value p y) (he' : value p (u+d) = value p (y+h))
    (hn : d = h → y ≠ u) : curve d h i (↑(u-i) : K) y := by
  have e : fac K u = fac K y := by rw [fac_mod (p := p), fac_mod (p := p) y, he]
  have e' : fac K (u+d) = fac K (y+h) := by rw [fac_mod (p := p), fac_mod (p := p) (y+h), he']
  rw [fac_add, fac_add y, e] at e'
  rw [curve, ← Nat.cast_add, Nat.sub_add_cancel hi]
  exact ⟨mul_left_cancel₀ (fac_ne_zero hp hy) e'.symm, fun hed hyn => hn hed
    (CharP.natCast_injOn_Iio K p (Set.mem_Iio.mpr hy) (Set.mem_Iio.mpr hu) hyn)⟩

lemma match_ratio [CharP K p] (hp : p.Prime) (hu : u < p) (hi : i ≤ u)
    (he : value p u = value p y) (k : ℕ) :
    ratio (i,k) (↑(u-i) : K) y = ↑(value p (y+k)) / fac K (u-i) := by
  rw [eq_div_iff (fac_ne_zero hp ((Nat.sub_le u i).trans_lt hu)), ← fac_mod (p := p)]
  have e : fac K u = fac K y := by rw [fac_mod (p := p), fac_mod (p := p) y, he]
  simp only [ratio]
  rw [mul_comm _ (fac K (u-i)), ← mul_assoc, ← fac_add, Nat.sub_add_cancel hi, e, ← fac_add]

/-- Possible projected pairs: a base point in the prime field and a ratio with
numerator in `A`. -/
def box (p : ℕ) (A : Finset ℕ) (z : K × K) : Prop :=
  ∃ b : ℕ × ℕ, (b.1 < p ∧ b.2 ∈ A) ∧ z = (↑b.1, (b.2:K) / fac K b.1)

lemma cap_box (p : ℕ) (A : Finset ℕ) : Cap (box (K := K) p A) (p * #A) := by
  rw [← Nat.mul_one (p * #A)]
  exact Cap.witness ((Cap.lt p).prod (Cap.mem A))
    (fun (z : K × K) b => z = (↑b.1, (b.2:K) / fac K b.1)) fun _ _ => Cap.unique
      fun _ _ h h' => h.trans h'.symm

lemma choose_extensions (S : Finset ℕ) (D N L : ℕ) :
    ∃ g : ℕ → Fin L → ℕ, ∀ y ∈ core S D N L, Function.Injective (g y) ∧
      ∀ r, g y r ∈ exts S D N y := by
  have h : ∀ y ∈ core S D N L, ∃ g : Fin L → ℕ, Function.Injective g ∧
      ∀ r, g r ∈ exts S D N y := by
    intro y hy
    let e := (exts S D N y).equivFin.symm
    have he := (mem_core.mp hy).2.2
    refine ⟨fun r => (e (Fin.castLE he r)).val, ?_, fun r => (e _).property⟩
    intro a b hab
    exact (Fin.castLE_injective he) (e.injective (Subtype.ext hab))
  choose! g hg using h
  exact ⟨g,hg⟩

abbrev Index (N L : ℕ) := (ℕ × ℕ) × Fin N × Fin L

def extend (g : ℕ → Fin L → ℕ) (a : Index N L) : Point K :=
  ⟨(a.2.1.val, g a.1.2 a.2.2), ↑(a.1.1-a.2.1.val), a.1.2⟩

lemma extend_inj [CharP K p] (hS : ∀ u ∈ S, u < p) {g : ℕ → Fin L → ℕ}
    (hg : ∀ y ∈ core S D N L, Function.Injective (g y)) (V : Finset (ℕ × ℕ))
    (hV : ∀ a ∈ V, matched (core S D N L) (value p) d h a.1 a.2) :
    Set.InjOn (extend (N := N) (K := K) g) ↑(V ×ˢ (univ : Finset (Fin N × Fin L))) := by
  rintro ⟨⟨u,y⟩,i,r⟩ h₁ ⟨⟨v,z⟩,j,s⟩ h₂ e
  have h₁ := hV (u,y) (mem_product.mp h₁).1
  have h₂ := hV (v,z) (mem_product.mp h₂).1
  obtain ⟨hu,hu',_⟩ := mem_core.mp h₁.1
  obtain ⟨hv,hv',_⟩ := mem_core.mp h₂.1
  have ha := congrArg Point.a e
  obtain ⟨hi,hr⟩ := Prod.mk.inj ha
  have hx : (↑(u-i.val):K) = ↑(v-j.val) := congrArg Point.x e
  have hy : (y:K) = z := congrArg Point.y e
  have he : u-i.val = v-j.val := CharP.natCast_injOn_Iio K p
    (Set.mem_Iio.mpr ((Nat.sub_le u i.val).trans_lt (hS _ hu)))
    (Set.mem_Iio.mpr ((Nat.sub_le v j.val).trans_lt (hS _ hv))) hx
  have ey : y = z := CharP.natCast_injOn_Iio K p
    (Set.mem_Iio.mpr (hS _ (mem_core.mp h₁.2.1).1))
    (Set.mem_Iio.mpr (hS _ (mem_core.mp h₂.2.1).1)) hy
  subst z
  have ei : i = j := Fin.ext hi
  have er := hg y h₁.2.1 hr
  dsimp at er hu' hv'
  have eu : u = v := by omega
  rw [eu,ei,er]

lemma extend_mem [CharP K p] (hp : p.Prime) (hS : ∀ u ∈ S, u < p)
    (hA : ∀ u ∈ S, value p u ∈ A) {g : ℕ → Fin L → ℕ}
    (hg : ∀ y ∈ core S D N L, ∀ r, g y r ∈ exts S D N y) (hd : h ≤ d) (hD : d < D)
    (a : Index N L) (ha : matched (core S D N L) (value p) d h a.1.1 a.1.2) :
    Point.valid d h N (extend (K := K) g a) ∧ box p A (extend (K := K) g a).proj := by
  rcases a with ⟨⟨u,y⟩,i,r⟩
  obtain ⟨hu,hy,_,_,he,he',hn⟩ := ha
  obtain ⟨hu,hu',_⟩ := mem_core.mp hu
  have h₁ := hS u hu
  have h₂ := hS y (mem_core.mp hy).1
  have hi := i.isLt.le.trans hu'
  obtain ⟨hk,hk',hk''⟩ := mem_exts.mp (hg y hy r)
  exact ⟨⟨⟨i.isLt, (hd.trans_lt hD).trans hk', hk⟩, match_curve hp h₁ h₂ hi he he' hn⟩,
    (u-i.val, value p (y + g y r)), ⟨(Nat.sub_le _ _).trans_lt h₁, hA _ hk''⟩,
    Prod.ext rfl (match_ratio hp h₁ hi he _)⟩

/-- Collision inequality, before specializing any parameters. -/
theorem match_bound_field (K : Type*) [Field K] [CharP K p] [IsAlgClosed K]
    (hp : p.Prime) (hS : ∀ u ∈ S, u < p) (hA : ∀ u ∈ S, value p u ∈ A)
    (hh : 0 < h) (hd : h ≤ d) (hD : d < D) (hN : D ≤ N) (hNp : N*N ≤ p)
    (V : Finset (ℕ × ℕ)) (hV : ∀ a ∈ V, matched (core S D N L) (value p) d h a.1 a.2) :
    (#V * (N*L))^2 ≤ p * #A * (#V * (N*L) * D^3 + 6*N^5*D^7) := by
  classical
  obtain ⟨g,hg⟩ := choose_extensions S D N L
  let T := (V ×ˢ (univ : Finset (Fin N × Fin L))).image (extend (K := K) g)
  have hT : ∀ u ∈ T, Point.valid d h N u ∧ box p A u.proj := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact extend_mem hp hS hA (fun _ hy => (hg _ hy).2) hd hD a (hV _ (mem_product.mp ha).1)
  have hT' : #T = #V * (N*L) := by
    unfold T
    rw [card_image_iff.mpr (extend_inj hS (fun _ hy => (hg _ hy).1) V hV)]
    simp
  have hdN := hD.trans_le hN
  have hdp := hdN.trans_le ((Nat.le_mul_of_pos_right N (Nat.zero_lt_of_lt hdN)).trans hNp)
  have h := Point.projection hh hd hdN.le hdp hNp T (fun u hu => (hT u hu).1) (cap_box p A)
    (fun u hu => (hT u hu).2)
  rw [hT'] at h
  exact h.trans (by gcongr; omega)

theorem match_bound (hp : p.Prime) (hS : ∀ u ∈ S, u < p) (hA : ∀ u ∈ S, value p u ∈ A)
    (hh : 0 < h) (hd : h ≤ d) (hD : d < D) (hN : D ≤ N) (hNp : N*N ≤ p)
    (V : Finset (ℕ × ℕ)) (hV : ∀ a ∈ V, matched (core S D N L) (value p) d h a.1 a.2) :
    (#V * (N*L))^2 ≤ p * #A * (#V * (N*L) * D^3 + 6*N^5*D^7) := by
  have : Fact p.Prime := ⟨hp⟩
  exact match_bound_field (AlgebraicClosure (ZMod p)) hp hS hA hh hd hD hN hNp V hV

end
end Erdos478
