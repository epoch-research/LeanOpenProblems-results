import Submission.LevelCharge11

/-! DepthKernel11. -/

namespace Erdos101.LevelSample
open Finset Function BigOperators
noncomputable section
open scoped Classical
variable {I V A : Type*} [Fintype I] [Nonempty I] [Fintype V] [Fintype A]

def cl (c : V → I → I → ℕ) (v : V) (l : ℕ) (x : I) : Finset I :=
  univ.filter (fun y => y=x ∨ l ≤ c v x y)

def maxCost (c : V → I → I → ℕ) : ℕ := univ.sup (fun v => univ.sup (fun x => univ.sup (c v x)))

omit [Nonempty I] in
lemma le_maxCost (c : V → I → I → ℕ) (v : V) (x y : I) : c v x y ≤ maxCost c :=
  (Finset.le_sup (f:=c v x) (mem_univ y)).trans ((Finset.le_sup (f:=fun x => univ.sup (c v x))
    (mem_univ x)).trans (Finset.le_sup (f:=fun v => univ.sup fun x => univ.sup (c v x)) (mem_univ v)))

abbrev BallIndex (c : V → I → I → ℕ) := {z : V × Fin (maxCost c) × Finset I //
    ∃ x, z.2.2 = cl c z.1 (z.2.1.val+1) x}

def Recenter (c : V → I → I → ℕ) := ∀ v l, 0 < l → ∀ x y, y ∈ cl c v l x → cl c v l y = cl c v l x

def ofDepths (c : V → I → I → ℕ) (hc : Recenter c) : Levels I V (BallIndex c) c where
  loc z := z.1.1
  depth z := z.1.2.1.val+1
  ball z := z.1.2.2
  positive _ := Nat.zero_lt_succ _
  unique := by
    intro ⟨⟨v,⟨l,S⟩⟩,s,hs⟩ ⟨⟨v',⟨l',T⟩⟩,t,ht⟩ i hi hi' h₁ h₂
    dsimp at *; subst v'; have e : l=l' := Fin.ext (Nat.succ.inj h₂); subst l'
    change S=cl c v (l.val+1) s at hs; change T=cl c v (l.val+1) t at ht; subst S; subst T
    apply Subtype.ext
    have he := (hc v _ (Nat.zero_lt_succ _) s i hi).symm.trans (hc v _ (Nat.zero_lt_succ _) t i hi')
    simp [he]
  within := by
    intro ⟨⟨v,⟨l,S⟩⟩,s,hs⟩ x y hx hy hne; dsimp at *; change S=cl c v (l.val+1) s at hs; subst S
    rw [←hc v _ (Nat.zero_lt_succ _) s x hx] at hy
    simpa [cl,hne] using hy
  exists_iff := by
    intro v x y hxy l hl; have ⟨hpos,hcost⟩ := mem_Icc.mp hl
    have hg := hcost.trans (le_maxCost c v x y)
    let j : Fin (maxCost c) := ⟨l-1,by omega⟩
    have e : j.val+1=l := by dsimp [j]; omega
    refine ⟨⟨⟨v,j,cl c v l x⟩,x,by simp [e]⟩,rfl,e,?_,?_⟩ <;> simp [cl,hcost]

omit [Nonempty I] [Fintype V] in
lemma recenter_of_ultra (c : V → I → I → ℕ) (cs : ∀ v x y, c v x y = c v y x)
    (cu : ∀ v x y z, x ≠ y → y ≠ z → x ≠ z → min (c v x y) (c v y z) ≤ c v x z) : Recenter c := by
  intro v l _ x y h; by_cases e : x=y
  · subst y; rfl
  have hxy : l ≤ c v x y := by simpa [cl,Ne.symm e] using h
  ext z
  simp only [cl,mem_filter,mem_univ,true_and]
  by_cases e₁ : z=x
  · subst z; simp [cs v y x,hxy]
  by_cases e₂ : z=y
  · subst z; simp [hxy]
  simp only [e₁,e₂,false_or]
  constructor
  · intro a; exact (le_min hxy a).trans (cu v x y z e (Ne.symm e₂) (Ne.symm e₁))
  · intro a; exact (le_min (cs v x y ▸ hxy) a).trans (cu v y x z (Ne.symm e) (Ne.symm e₁) (Ne.symm e₂))


def side (L U : ℕ) := 96*L*U+1
def batch (L U : ℕ) := (side L U)^2
def deg (L U : ℕ) := 2*side L U
def gate (L U : ℕ) := 1+2*batch L U+192*L*U*batch L U+48*L*(batch L U)^2

def rectangle (L U : ℕ) : Fin (batch L U + batch L U) ↪ Fin (deg L U + 1) × Fin (deg L U + 1) :=
  Classical.choice (Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; dsimp [deg,batch]; nlinarith))

private lemma absorb {s L U H n k E v : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hk : 0 < k) (hE : 0 ≤ E) (_hn : 0 ≤ n)
    (h₁ : 96*L*U ≤ s) (h₂ : 192*L*U*s^2 ≤ k) (h₃ : 48*L*(s^2)^2 ≤ k)
    (hne : k*E ≤ n^2)
    (hb : s^2*s^2*v ≤ 8*U*n^2*H*((2*s)*(s^2+s^2)+(s^2+s^2)^3*(1/k))+16*E*(s^2)^3*s^2*H) :
    L*v ≤ H*n^2 := by
  have ha := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ n^2*H*s^3 by positivity)
  have pp : 192*L*U*s^2*(1/k) ≤ 1 := by rw [mul_one_div]; exact (div_le_one hk).mpr h₂
  have hh := mul_le_mul_of_nonneg_right pp (show 0 ≤ n^2*H*s^4 by positivity)
  have he := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₃ hE).trans hne) (show 0 ≤ s^4*H by positivity)
  have hr := mul_le_mul_of_nonneg_left hb (show 0 ≤ 3*L by positivity)
  apply le_of_mul_le_mul_left (a:=3*s^4) _ (by positivity)
  linarith only [ha,hh,he,hr]

lemma uniform {K : Type*} [Field K] (L U : ℕ) (c : V → I → I → ℕ) (hc : Recenter c) (w : V → ℕ)
    (x y : I → K) (b u v : A → I) (H : ℕ) (hn : gate L U ≤ Fintype.card I)
    (hdiag : ∀ p i, c p i i = 0) (sep₁ : ∀ a, b a ≠ u a) (sep₂ : ∀ a, b a ≠ v a)
    (re₁ : ∀ i j, #(univ.filter (fun a => b a = i ∧ u a = j)) ≤ U)
    (re₂ : ∀ i j, #(univ.filter (fun a => b a = i ∧ v a = j)) ≤ U)
    (rare : ∀ p l i, 0 < l → gate L U * (Levels.mixed b u v (cl c p l i)).card ≤ (Fintype.card I)^2)
    (curve : ∀ g : MvPolynomial (Fin 2) K, g ≠ 0 → g.totalDegree ≤ 2*deg L U →
      gate L U * #(univ.filter (fun i => MvPolynomial.eval ![x i,y i] g = 0)) ≤ Fintype.card I)
    (pair : ∀ i j, ∑ p, w p*c p i j ≤ 2*H)
    (good : ∀ a : Fin (batch L U + batch L U) → I,
      (Matrix.of (fun j => vec (rectangle L U) (x (a j)) (y (a j)))).det ≠ 0 →
        Levels.score c w a ≤ 2*deg L U*(batch L U+batch L U)*H) :
    (L:ℝ)*Levels.variation c w b u v ≤ H*(Fintype.card I : ℝ)^2 := by
  classical
  let D := ofDepths c hc
  let n := Fintype.card I
  let k := gate L U
  let E := n^2/k
  let s := side L U
  let m := batch L U
  have ks : 0 < k := by dsimp [k,gate]; omega
  have hsize : 2*m ≤ n := le_trans (by dsimp [k,m,gate]; omega : 2*m ≤ k) hn
  have kr : (0:ℝ) < k := by exact_mod_cast ks
  have es : k*E ≤ n^2 := by dsimp [E]; rw [mul_comm]; apply Nat.div_mul_le_self
  have hrare : ∀ z ∉ D.lightSet m, #(Levels.mixed b u v (D.ball z)) ≤ E := by
    intro z _; change _ ≤ n^2/k; rw [Nat.le_div_iff_mul_le ks,mul_comm]
    obtain ⟨i,hi⟩ := z.2; change k*#(Levels.mixed b u v z.1.2.2) ≤ n^2
    rw [hi]; exact rare _ _ _ (Nat.zero_lt_succ _)
  have hcurve (g : MvPolynomial (Fin 2) K) (hg : g ≠ 0) (hd : g.totalDegree ≤ 2*deg L U) :
      (𝔼 i, if MvPolynomial.eval ![x i,y i] g = 0 then (1:ℝ) else 0) ≤ 1/k := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α:=I)) kr]
    rw [one_mul,mul_comm]; exact_mod_cast curve g hg hd
  have hr := D.discrepancy_bound (rectangle L U).injective w x y (1/k) (by positivity) H E U b u v hsize hdiag
    sep₁ sep₂ re₁ re₂ hrare hcurve pair good
  have a₁ : 96*L*U ≤ s := by dsimp [s,side]; omega
  have a₂ : 192*L*U*s^2 ≤ k := by dsimp [k,gate,batch,s]; omega
  have a₃ : 48*L*(s^2)^2 ≤ k := by dsimp [k,gate,batch,s]; omega
  have sp : 0 < s := by dsimp [s,side]; omega
  apply absorb (s:=(s:ℝ)) (k:=(k:ℝ)) (E:=(E:ℝ)) (U:=(U:ℝ)) (by exact_mod_cast sp) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) kr (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast a₁) (by exact_mod_cast a₂)
    (by exact_mod_cast a₃) (by exact_mod_cast es)
  simpa only [batch,deg,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hr

omit [Fintype I] [Nonempty I] [Fintype V] [Fintype A] in
lemma abs_nat (i j : ℕ) : |(i:ℝ)-j| = i.dist j := by
  rcases le_total i j with h|h
  · have e : (i:ℝ) ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith),Nat.dist_eq_sub_of_le h,Nat.cast_sub h]; ring
  · have e : (j:ℝ) ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith),Nat.dist_comm,Nat.dist_eq_sub_of_le h,Nat.cast_sub h]

omit [Fintype I] [Nonempty I] in
lemma variation_cast (c : V → I → I → ℕ) (w : V → ℕ) (b u v : A → I) :
    Levels.variation c w b u v = ↑(∑ a, ∑ p, w p * (c p (b a) (u a)).dist (c p (b a) (v a))) := by
  simp [Levels.variation,abs_nat]


end
end Erdos101.LevelSample
