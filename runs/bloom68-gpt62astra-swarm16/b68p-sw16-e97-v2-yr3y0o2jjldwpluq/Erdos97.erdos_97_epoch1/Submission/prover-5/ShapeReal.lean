import Submission.ShapeCheck
import Submission.NumRoot

/-! # Realization of the four-regular exposed unit-distance graph -/
namespace Shape97
open E97Cert
noncomputable section
attribute [local irreducible] X Y XC YC nx ny H L C aa ab ba bb edge r0
set_option maxHeartbeats 1000000

local notation "D" => ((2:ℝ)^96)
local notation "ε" => ((1:ℝ)/2^70)

def lin (a : Fin 56 → ℤ) (t : Fin 56 → ℝ) : ℝ := ∑ p, (a p : ℝ)*t p

private theorem perturb (t : Fin 56 → ℝ) (hbox : ∀ p, |t p-(C p:ℝ)/D| ≤ ε)
    (a : Fin 56 → ℤ) (h : ∑ p, |a p| ≤ 4) :
    |lin a t - ((∑ p, a p*C p : ℤ):ℝ)/D| ≤ 4*ε := by
  calc
    _ = |∑ p, (a p:ℝ)*(t p-(C p:ℝ)/D)| := by
      simp only [lin, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib,
        ← mul_div_assoc, ← Finset.sum_div]
    _ ≤ ∑ p, |(a p:ℝ)*(t p-(C p:ℝ)/D)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, |(a p:ℝ)| * ε := by
      apply Finset.sum_le_sum; intro p _; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbox _) (abs_nonneg _)
    _ = (∑ p, |(a p:ℝ)|)*ε := by rw [Finset.sum_mul]
    _ ≤ 4*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem combo {A B M N : Fin 56 → ℤ} {u v : ℤ} (t : Fin 56 → ℝ)
    (h : ∀ p, 2*(A p - B p) = u*M p+v*N p) :
    2*(lin A t - lin B t) = (u:ℝ)*lin M t+(v:ℝ)*lin N t := by
  calc
    _ = ∑ p, (2*((A p:ℝ)-(B p:ℝ)))*t p := by
      simp only [lin, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    _ = ∑ p, ((u:ℝ)*(M p:ℝ)+(v:ℝ)*(N p:ℝ))*t p := Finset.sum_congr rfl fun p _ =>
      congrArg (fun z : ℝ => z*t p) (by exact_mod_cast h p)
    _ = _ := by simp only [lin, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem squared (t : Fin 56 → ℝ) (eqs : ∀ r, (lin (H r) t)^2 + 3*(lin (L r) t)^2 = 4)
    (i : Fin 168) (k : Fin 4) :
    (lin (X i) t-lin (X (edge i k)) t)^2 + 3*(lin (Y i) t-lin (Y (edge i k)) t)^2 = 4 := by
  obtain ⟨wa,wb,wc,we⟩ := weight i k
  let a : ℝ := aa i k; let b : ℝ := ab i k
  let c : ℝ := ba i k; let d : ℝ := bb i k
  let h := lin (H (r0 i k)) t; let l := lin (L (r0 i k)) t
  have dx : 2*(lin (X i) t-lin (X (edge i k)) t) = a*h+b*l := combo t (fun p => (we p).1)
  have dy : 2*(lin (Y i) t-lin (Y (edge i k)) t) = c*h+d*l := combo t (fun p => (we p).2)
  have ha : a^2+3*c^2=4 := by dsimp only [a,c]; exact_mod_cast wa
  have hb : b^2+3*d^2=12 := by dsimp only [b,d]; exact_mod_cast wb
  have hc : a*b+3*c*d=0 := by dsimp only [a,b,c,d]; exact_mod_cast wc
  have hl : h^2+3*l^2=4 := eqs _
  calc
    _ = ((2*(lin (X i) t-lin (X (edge i k)) t))^2+3*(2*(lin (Y i) t-lin (Y (edge i k)) t))^2)/4 := by ring
    _ = ((a^2+3*c^2)*h^2+2*(a*b+3*c*d)*h*l+(b^2+3*d^2)*l^2)/4 := by rw [dx, dy]; ring
    _ = _ := by rw [ha,hb,hc]; linarith only [hl]

/-- A system of 168 exposed sites with four unit-length neighbors at every site. -/
theorem coordinates : ∃ x y u v : Fin 168 → ℝ,
    (∀ i j : Fin 168, i ≠ j → u i*x j+v i*y j < u i*x i+v i*y i) ∧
    (∀ i, Function.Injective (edge i)) ∧
    (∀ i k, (x i-x (edge i k))^2 + (y i-y (edge i k))^2 = 1) := by
  obtain ⟨t,hbox,eqs⟩ := root168
  rw [show (2:ℝ)^(-70:ℤ) = ε by norm_num] at hbox
  let Xv (i : Fin 168) := lin (X i) t
  let Yv (i : Fin 168) := lin (Y i) t
  let F (i j : Fin 168) := (nx i:ℝ)*Xv j+(ny i:ℝ)*Yv j
  let Fc (i j : Fin 168) := ((nx i:ℝ)*(XC j:ℝ)+(ny i:ℝ)*(YC j:ℝ))/D
  have hx (j : Fin 168) : |Xv j-(XC j:ℝ)/D| ≤ 4*ε := by rw [xc_eq]; exact perturb t hbox _ (rowX j)
  have hy (j : Fin 168) : |Yv j-(YC j:ℝ)/D| ≤ 4*ε := by rw [yc_eq]; exact perturb t hbox _ (rowY j)
  have bound (i j : Fin 168) : |F i j-Fc i j| ≤ 4*ε*(|(nx i:ℝ)|+|(ny i:ℝ)|) := by
    calc
      _ = |(nx i:ℝ)*(Xv j-(XC j:ℝ)/D)+(ny i:ℝ)*(Yv j-(YC j:ℝ)/D)| := by congr 1; dsimp only [F,Fc]; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ |(nx i:ℝ)| * (4*ε)+|(ny i:ℝ)| * (4*ε) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _))
      _ = _ := by ring
  have sep (i j : Fin 168) (h : i ≠ j) : F i j < F i i := by
    have g : 8*(2:ℝ)^26*(|(nx i:ℝ)|+|(ny i:ℝ)|) < (nx i:ℝ)*((XC i:ℝ)-(XC j:ℝ))+(ny i:ℝ)*((YC i:ℝ)-(YC j:ℝ)) := by exact_mod_cast gap i j h
    have g' : 8*ε*(|(nx i:ℝ)|+|(ny i:ℝ)|) < Fc i i - Fc i j := by
      dsimp only [Fc]; rw [← sub_div, lt_div_iff₀ (by norm_num : 0 < D)]
      convert g using 1 <;> first | rfl | ring
    linarith only [g', (abs_le.mp (bound i i)).1, (abs_le.mp (bound i j)).2]
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  refine ⟨fun i => Xv i/2, fun i => Real.sqrt 3*Yv i/2,
    fun i => (nx i:ℝ), fun i => (ny i:ℝ)/Real.sqrt 3, ?_, edge_inj, ?_⟩
  · have id (i j : Fin 168) : (nx i:ℝ)*(Xv j/2)+((ny i:ℝ)/Real.sqrt 3)*(Real.sqrt 3*Yv j/2) = F i j/2 := by
      dsimp only [F]; field_simp
    intro i j hij; rw [id, id]; exact div_lt_div_of_pos_right (sep i j hij) (by norm_num)
  · intro i k
    have hu := squared t eqs i k
    change (Xv i-Xv (edge i k))^2+3*(Yv i-Yv (edge i k))^2=4 at hu
    calc
      _ = ((Xv i-Xv (edge i k))^2+(Real.sqrt 3)^2*(Yv i-Yv (edge i k))^2)/4 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), hu]; norm_num

end
end Shape97
