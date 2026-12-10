import Submission.NoFiveCert.UnSat

/-! # Arithmetic certificates for the finite palette graph -/
namespace Erdos508.NoFive
open Complex
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def Pt.z (p : Pt) : ℂ :=
  ⟨((p.a:ℝ) - p.d * (√3 * √11))/12, ((p.b:ℝ)*√3 + p.c*√11)/12⟩

lemma Pt.z_sub (p q : Pt) : (p.sub q).z = p.z - q.z := by
  apply Complex.ext <;> simp only [sub_re, sub_im, Pt.z, Pt.sub] <;> push_cast <;> ring

theorem Pt.unit_norm (p : Pt) (h : p.isUnit) : ‖p.z‖ = 1 := by
  rcases of_decide_eq_true h with ⟨h₁,h₂⟩
  have hh₁ : (p.a:ℝ)*p.d=p.b*p.c := by exact_mod_cast h₁
  have hh₂ : (p.a:ℝ)^2+3*p.b^2+11*p.c^2+33*p.d^2=(144:ℝ) := by exact_mod_cast h₂
  rw [Complex.norm_def, show p.z.normSq = 1 from ?_, Real.sqrt_one]
  calc
    p.z.normSq = ((p.a:ℝ)^2 + (√3)^2*p.b^2 + (√11)^2*p.c^2 + (√3)^2*(√11)^2*p.d^2 +
        2*(√3)*(√11)*(p.b*p.c-p.a*p.d))/144 := by simp only [Pt.z, Complex.normSq_apply]; ring
    _ = 1 := by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3), Real.sq_sqrt (by norm_num : (0:ℝ)≤11),
        hh₁, sub_self, mul_zero, add_zero]
      linarith

theorem Pt.transverse_cross (p q : Pt) (h : p.transverse q) :
    ((starRingEnd ℂ p.z) * q.z).im ≠ 0 := by
  let x : ℝ := p.a*q.b - 11*p.d*q.c - q.a*p.b + 11*q.d*p.c
  let y : ℝ := p.a*q.c - 3*p.d*q.b - q.a*p.c + 3*q.d*p.b
  have h3 : (√3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have h11 : (√11)^2=(11:ℝ) := Real.sq_sqrt (by norm_num)
  have hxy : 3*x^2 ≠ 11*y^2 := by
    dsimp [x,y]; exact_mod_cast of_decide_eq_true h
  have hform : ((starRingEnd ℂ p.z)*q.z).im = (x*√3 + y*√11)/144 := by
    calc
      _ = (((p.a:ℝ)*q.b - (√11)^2*p.d*q.c - q.a*p.b + (√11)^2*q.d*p.c)*√3 +
        ((p.a:ℝ)*q.c - (√3)^2*p.d*q.b - q.a*p.c + (√3)^2*q.d*p.b)*√11)/144 := by
        simp only [Pt.z, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      _ = _ := by rw [h3,h11]
  intro h0
  rw [hform] at h0
  have h₁ : x*√3 = -(y*√11) := by linarith
  have h₂ := congrArg (fun a : ℝ => a^2) h₁
  simp only [neg_sq, mul_pow, h3, h11] at h₂
  apply hxy; linarith

/-- At two distinct adjacent shell vertices, choose two distinct colors on each side;
   the remaining color is used to complete the list to a permutation. -/
theorem perm4 {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ σ : Fin 5 → Fin 5, Function.Bijective σ ∧ σ 0=a ∧ σ 1=b ∧ σ 2=c ∧ σ 3=d := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin 5, e ∉ ({a,b,c,d} : Finset (Fin 5)) := by
    by_contra! h
    have heq : ({a,b,c,d} : Finset (Fin 5)) = Finset.univ := Finset.eq_univ_of_forall h
    have hc := Finset.card_le_four (a:=a) (b:=b) (c:=c) (d:=d)
    rw [heq, Finset.card_univ, Fintype.card_fin] at hc; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  let σ : Fin 5 → Fin 5 := ![a,b,c,d,e]
  have hinj : Function.Injective σ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [σ, eq_comm]
  exact ⟨σ, ⟨hinj,Finite.surjective_of_injective hinj⟩,rfl,rfl,rfl,rfl⟩

theorem no_lists {P : Fin 90 → Fin 5 → Prop} (nonempty : ∀ v, ∃ i, P v i)
    (shell : ∀ v : Fin 90, ‖(V v).z‖=1 → ∀ i, ∃ j, j ≠ i ∧ P v j)
    (edge : ∀ v w : Fin 90, ‖(V v).z - (V w).z‖ = 1 → ((starRingEnd ℂ (V v).z)*(V w).z).im ≠ 0 →
      ∀ i, P v i → P w i → False) : False := by
  have S (v : Fin 90) (h : (V v).isUnit) := shell v ((V v).unit_norm h)
  have E (v w : Fin 90) (h : ((V v).sub (V w)).isUnit) (h' : (V v).transverse (V w)) :=
    edge v w (by rw [←Pt.z_sub]; exact Pt.unit_norm _ h) (Pt.transverse_cross _ _ h')
  have E₀ : ∀ i, P 0 i → P 2 i → False := E 0 2 (by decide) (by decide)
  obtain ⟨a,ha⟩ := nonempty 0
  obtain ⟨b,hba,hb⟩ := S 0 (by decide) a
  obtain ⟨c,hc⟩ := nonempty 2
  obtain ⟨d,hdc,hd⟩ := S 2 (by decide) c
  obtain ⟨σ,hσ,h0,h1,h2,h3⟩ := perm4 hba.symm hdc.symm
    (fun t => E₀ _ ha (t ▸ hc)) (fun t => E₀ _ ha (t ▸ hd))
    (fun t => E₀ _ hb (t ▸ hc)) (fun t => E₀ _ hb (t ▸ hd))
  apply unsat (P:=fun v i => P v (σ i))
  refine ⟨?_, ?_, fun v w h h' i => E v w h h' (σ i), ?_, ?_, ?_, ?_⟩
  · intro v; obtain ⟨c,h⟩ := nonempty v; obtain ⟨i,rfl⟩ := hσ.surjective c; exact ⟨i,h⟩
  · intro v h i
    obtain ⟨c,hi,hc⟩ := S v h (σ i); obtain ⟨j,rfl⟩ := hσ.surjective c
    exact ⟨j, fun hj => hi (congrArg σ hj), hc⟩
  · exact h0.symm ▸ ha
  · exact h1.symm ▸ hb
  · exact h2.symm ▸ hc
  · exact h3.symm ▸ hd

end Erdos508.NoFive
namespace HN
open Erdos508.NoFive Complex

/-- Eliminates the masks whose existence would follow from any five-way closure point. -/
theorem no_five_masks (M : Fin 90 → Finset (Fin 5)) (lab : Fin 90 → Fin 5)
    (hmem : ∀ v, lab v ∈ M v)
    (hcard : ∀ v : Fin 90, ‖(V v).z‖=1 → 2 ≤ (M v).card)
    (hsep : ∀ v w : Fin 90, ‖(V v).z - (V w).z‖=1 →
       ((V v).z.re * (V w).z.im - (V v).z.im * (V w).z.re) ≠ 0 → Disjoint (M v) (M w)) : False := by
  apply Erdos508.NoFive.no_lists (P:=fun v i => i ∈ M v)
  · exact fun v => ⟨lab v,hmem v⟩
  · intro v hu i
    by_contra! h
    have hs : M v ⊆ {i} := by
      intro c hc; apply Finset.mem_singleton.mpr; by_contra hcinc; exact h c hcinc hc
    have hn := Finset.card_le_card hs
    have hh := hcard v hu
    simp only [Finset.card_singleton] at hn
    omega
  · intro v w hu ht
    have hh : (V v).z.re * (V w).z.im - (V v).z.im * (V w).z.re ≠ 0 := by
      simpa only [Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul, ←sub_eq_add_neg] using ht
    exact fun _ hc hd => Finset.disjoint_left.mp (hsep v w hu hh) hc hd

end HN
