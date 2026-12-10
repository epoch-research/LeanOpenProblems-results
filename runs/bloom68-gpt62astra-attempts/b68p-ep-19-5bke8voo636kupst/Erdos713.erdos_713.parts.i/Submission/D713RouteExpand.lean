import Submission.D713RouteDensity

/-! Finite substochastic expansion, including the superlinear iteration. No mixing-time,
connectivity, or regularity assumption is made on the input graph. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {g A N D : ℝ}

/-- `N` is the size *before* peeling, `D` the degree cap. -/
structure Core (G : SimpleGraph V) (g A N D : ℝ) where
  live : Finset V
  gpos : 0 < g
  Aone : 1 ≤ A
  Npos : 0 < N
  Dpos : 0 < D
  size : (live.card : ℝ) ≤ N
  volume : N*D/(2*A) ≤ cut G live live
  deg : ∀ x ∈ live, D/(8*A) ≤ (row G live x).card ∧ (row G live x).card ≤ D
  budget : ∀ s t : Finset V, s ⊆ live → t ⊆ live →
    (cut G s t : ℝ)/(N*D) ≤ (((s ∪ t).card : ℝ)/N)^(1+g)

theorem extract_core (G : SimpleGraph V) (s : Finset V) (hg : 0 < g) (hA : 1 ≤ A)
    (hcap : 8*(2:ℝ)^(1+g) ≤ A^g) (he : 0 < cut G s s) :
    ∃ N D : ℝ, ∃ C : Core G g A N D, C.live ⊆ s ∧ N ≤ s.card ∧
      A*((cut G s s:ℝ)/(s.card:ℝ)^(1+g))*N^g ≤ D := by
  obtain ⟨X,hX,M,hM,hn,eqn,lb,b⟩ := maximize G s (by linarith : 0 < 1+g) he
  let N : ℝ := X.card
  let d := M*N^g
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn.card_pos
  have ha : 0 < A := by linarith
  have hd : 0 < d := mul_pos hM (Real.rpow_pos_of_pos hN _)
  have e : (cut G X X : ℝ) = N*d := by
    rw [← eqn, Real.rpow_add hN,Real.rpow_one]; dsimp [N,d]; ring
  obtain ⟨Y,hY,vol,deg⟩ := regularize G hg ha hcap hM hn (d := d) rfl e b
  refine ⟨N,A*d,⟨Y,hg,hA,hN,mul_pos ha hd,by dsimp [N]; exact_mod_cast card_le_card hY,?_,?_,?_⟩,
    hY.trans hX,by dsimp [N]; exact_mod_cast card_le_card hX,?_⟩
  · change N*d/2 ≤ _ at vol; convert vol using 1; field_simp
  · intro x hx; convert deg x hx using 2; field_simp
  · intro s t hs ht
    rw [Real.div_rpow (by positivity) hN.le,div_le_div_iff₀ (mul_pos hN (mul_pos ha hd)) (Real.rpow_pos_of_pos hN _)]
    have h := b s t (hs.trans hY) (ht.trans hY)
    have hn' : 0 ≤ N^(1+g) := by positivity
    have h' := mul_le_mul_of_nonneg_right h hn'
    rw [Real.rpow_add hN,Real.rpow_one] at h' ⊢
    have := mul_le_mul_of_nonneg_right hA (show 0 ≤ (((s ∪ t).card:ℝ)^(1+g))*(N*d) by positivity)
    dsimp only [d] at this ⊢; linarith only [h',this]
  · dsimp [d]; grw [lb]; ring_nf; rfl

namespace Core
variable (C : Core G g A N D)
/-- The walk kernel applied to an endpoint event. -/
def mass (U : Finset V) : ℕ → V → ℝ
  | 0,x => if x ∈ U then 1 else 0
  | k+1,x => (∑ y ∈ row G C.live x, mass U k y)/D

theorem mass_range (U : Finset V) (k : ℕ) {x} (hx : x ∈ C.live) :
    0 ≤ C.mass U k x ∧ C.mass U k x ≤ 1 := by
  induction k generalizing x with
  | zero => simp only [mass]; split <;> norm_num
  | succ k ih =>
    have h y (hy : y ∈ row G C.live x) := ih (mem_filter.mp hy).1
    constructor
    · exact div_nonneg (sum_nonneg fun y hy ↦ (h y hy).1) C.Dpos.le
    · apply (div_le_iff₀ C.Dpos).mpr
      simpa using (sum_le_sum (s := row G C.live x) fun y hy ↦ (h y hy).2).trans ((by simpa using (C.deg x hx).2) : (∑ _ ∈ row G C.live x,(1:ℝ)) ≤ D)

/-- A positive kernel level sends a positive proportion of the cap into the next level. -/
theorem level_row (U : Finset V) (k : ℕ) {a : ℝ} (ha : 0 < a) {x} (hx : x ∈ C.live)
    (hm : a ≤ C.mass U (k+1) x) :
    a/2*D ≤ (row G (C.live.filter (fun y ↦ a/2 ≤ C.mass U k y)) x).card := by
  let T := C.live.filter (fun y ↦ a/2 ≤ C.mass U k y)
  have h (y) (hy : y ∈ row G C.live x) : C.mass U k y ≤ (if y ∈ T then 1 else 0) + a/2 := by
    have hy' := (mem_filter.mp hy).1
    split_ifs with h
    · linarith [(C.mass_range U k hy').2]
    · have : ¬ a/2 ≤ C.mass U k y := fun hh ↦ h (mem_filter.mpr ⟨hy',hh⟩); linarith
  have f : (row G C.live x).filter (· ∈ T) = row G T x := by ext y; simp [T,row]; tauto
  have eq₁ : (∑ y ∈ row G C.live x, if y ∈ T then (1:ℝ) else 0) = (row G T x).card := by
    rw [← sum_filter,f]; simp
  have hh' := sum_le_sum h
  rw [sum_add_distrib,eq₁,sum_const,nsmul_eq_mul] at hh'
  have h₁ := (le_div_iff₀ C.Dpos).mp hm
  linarith only [h₁,hh',mul_le_mul_of_nonneg_right (C.deg x hx).2 (by positivity : 0 ≤ a/2)]

/-- One normalized reverse growth step. Its coefficient is independent of the order. -/
theorem growth {s t : Finset V} (hs : s ⊆ C.live) (ht : t ⊆ C.live)
    {a : ℝ} (ha : 0 < a) (rows : ∀ x ∈ s, a*D ≤ (row G t x).card) :
    (s.card:ℝ)/N ≤ ((1/a+1)^(1+g)/a) * ((t.card:ℝ)/N)^(1+g) := by
  have lower : (s.card:ℝ)*(a*D) ≤ cut G s t := by simpa [cut] using sum_le_sum rows
  have upper : (cut G s t:ℝ) ≤ t.card * D := by
    rw [cut_comm]; simpa [cut] using sum_le_sum (s := t) fun x hx ↦
      (show ((row G s x).card:ℝ) ≤ (row G C.live x).card by exact_mod_cast card_le_card (row_mono G hs x)).trans (C.deg x (ht hx)).2
  have hst : (s.card:ℝ)*a ≤ t.card := le_of_mul_le_mul_right (by linarith only [lower,upper] : (s.card:ℝ)*a*D ≤ t.card*D) C.Dpos
  have hu : ((s ∪ t).card:ℝ)/N ≤ (1/a+1)*(t.card/N) := by
    have h' : ((s ∪ t).card:ℝ) ≤ s.card+t.card := by exact_mod_cast card_union_le s t
    rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ C.Npos.le
    field_simp; nlinarith only [hst,mul_le_mul_of_nonneg_right h' ha.le]
  have h := (C.budget s t hs ht).trans (Real.rpow_le_rpow (by have := C.Npos; positivity) hu (by linarith [C.gpos]))
  rw [Real.mul_rpow (by positivity) (div_nonneg (Nat.cast_nonneg _) C.Npos.le)] at h
  have hn := C.Npos; have hd := C.Dpos
  have h₁ : (s.card:ℝ)/N*a ≤ (cut G s t:ℝ)/(N*D) := by
    calc _ = ((s.card:ℝ)*(a*D))/(N*D) := by field_simp
         _ ≤ _ := div_le_div_of_nonneg_right lower (by positivity)
  have h₂ := h₁.trans h
  have hz := (le_div_iff₀ ha).2 h₂
  calc _ ≤ _ := hz
       _ = _ := by ring

/-- Iterated level set constant, intentionally not optimized. -/
def growthConst (g : ℝ) : ℕ → ℝ → ℝ
  | 0,_ => 1
  | k+1,a => ((1/(a/2)+1)^(1+g)/(a/2))*(growthConst g k (a/2))^(1+g)

theorem growthConst_pos (k : ℕ) {a : ℝ} (ha : 0 < a) : 0 < growthConst g k a := by
  induction k generalizing a with
  | zero => norm_num [growthConst]
  | succ k ih => simp only [growthConst]; have := ih (by positivity : 0 < a/2); positivity

theorem levels (U : Finset V) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ((C.live.filter (fun x ↦ a ≤ C.mass U k x)).card:ℝ)/N ≤
      growthConst g k a * ((U.card:ℝ)/N)^((1+g)^k : ℝ) := by
  induction k generalizing a with
  | zero =>
    have h : C.live.filter (fun x ↦ a ≤ C.mass U 0 x) ⊆ U := by intro x hx; by_contra hn; simpa [mass,hn,ha.not_ge] using (mem_filter.mp hx).2
    simpa [growthConst] using div_le_div_of_nonneg_right (show (_:ℝ) ≤ _ by exact_mod_cast card_le_card h) C.Npos.le
  | succ k ih =>
    have h := C.growth (filter_subset ..) (filter_subset ..) (by positivity : 0 < a/2)
      (fun x hx ↦ C.level_row U k ha (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    refine h.trans ?_
    have hn := C.Npos; have hg := C.gpos
    have h' := Real.rpow_le_rpow (by positivity) (ih (by positivity : 0 < a/2)) (by linarith : 0 ≤ 1+g)
    have := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (1/(a/2)+1)^(1+g)/(a/2))
    rw [Real.mul_rpow (growthConst_pos k (by positivity)).le (by positivity),← Real.rpow_mul (by positivity)] at this
    simpa [growthConst,pow_succ,mul_assoc] using this

/-- Large heavy endpoint support from a single root with positive mass into `U`. -/
theorem endpoints (U : Finset V) (k : ℕ) {a : ℝ} (ha : 0 < a) {x} (hx : x ∈ C.live)
    (hm : a ≤ C.mass U k x) :
    (1/growthConst g k a)^((1+g)^k : ℝ)⁻¹ * N^(1-((1+g)^k : ℝ)⁻¹) ≤ U.card := by
  have hn := C.Npos; have hg := C.gpos
  have hc := growthConst_pos (g := g) k ha
  have hp : (0:ℝ) < (1+g)^k := by positivity
  have h₁ : 1/N ≤ ((C.live.filter (fun x ↦ a ≤ C.mass U k x)).card:ℝ)/N := by
    gcongr; exact_mod_cast card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,hm⟩⟩
  have h₂ := h₁.trans (C.levels U k ha)
  have h₃ : (1/growthConst g k a)/N ≤ ((U.card:ℝ)/N)^((1+g)^k : ℝ) := by
    apply (div_le_iff₀ hn).mpr; apply (div_le_iff₀ hc).mpr
    have := (div_le_iff₀ hn).mp h₂; linarith only [this]
  have h₄ := (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hp).mpr h₃
  rw [Real.div_rpow (by positivity) hn.le,div_le_div_iff₀ (by positivity) hn] at h₄
  apply le_of_mul_le_mul_right _ (by positivity : 0 < N^(((1+g)^k:ℝ)⁻¹))
  rwa [mul_assoc,← Real.rpow_add hn,sub_add_cancel, Real.rpow_one]

end Core
end
end D713.Route
