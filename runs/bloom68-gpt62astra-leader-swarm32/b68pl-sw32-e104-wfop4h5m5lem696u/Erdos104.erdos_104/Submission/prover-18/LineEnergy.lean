import Submission.LineIncidence

/-! # Counting line chords with third point arbitrary -/
noncomputable section
open Finset
namespace Erdos104.LineQuartic

/-- The symmetric chord relation includes possible doubled roots and both chord orientations. -/
def chords (A : Finset ℝ) (P : Finset Pt) : ℕ := ∑ z∈A, ∑p∈P, (row A p z).card

private def wedges (A : Finset ℝ) (p q : Pt) : ℕ := ∑ z∈A, (row A p z).card*(row A q z).card

private lemma wedges_symm (A : Finset ℝ) (p q : Pt) : wedges A p q = wedges A q p := by
  unfold wedges; apply sum_congr rfl; intro _ _; rw [mul_comm]

private lemma wedges_trace (A : Finset ℝ) {p q : Pt} (hp : 0<p.2) :
    wedges A p q ≤ ∑k : Key, (trace A p q k).card := by
  classical
  let S := A.sigma fun z => row A p z ×ˢ row A q z
  let T := univ.sigma fun k => trace A p q k
  let f (a : Σ (_ : ℝ), Pt) : Σ (_ : Key), Pt := ⟨key p q a.2.1 a.1 a.2.2,a.2⟩
  have : S.card ≤ T.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨z,⟨x,y⟩⟩ h
      obtain ⟨hz,hs⟩ := mem_sigma.mp h; obtain ⟨hx,hy⟩ := mem_product.mp hs
      obtain ⟨hx,hp⟩ := mem_filter.mp hx; obtain ⟨hy,hq⟩ := mem_filter.mp hy
      exact mem_sigma.mpr ⟨mem_univ _,mem_trace.mpr ⟨mem_product.mpr ⟨hx,hy⟩,z,hz,(hit_symm ..).mp hp,(hit_symm ..).mp hq,rfl⟩⟩
    · rintro ⟨z,xy⟩ hz ⟨Z,XY⟩ hZ he
      have hxy := congrArg Sigma.snd he
      change xy=XY at hxy; subst XY
      have hsign := congrArg (fun w : Σ (_:Key),Pt => w.1.2.1) he
      change sign _ _ = sign _ _ at hsign
      have hz := (hit_symm ..).mp (mem_filter.mp (mem_product.mp (mem_sigma.mp hz).2).1).2
      have hZ := (hit_symm ..).mp (mem_filter.mp (mem_product.mp (mem_sigma.mp hZ).2).1).2
      have hn : (xy.1-p.1)^2+p.2^2 ≠ 0 := by positivity
      have hh : (z-p.1)^2+p.2^2=(Z-p.1)^2+p.2^2 := mul_left_cancel₀ hn (hz.trans hZ.symm)
      have hh := add_right_cancel hh
      have e : z=Z := by
        by_cases h : p.1≤z
        · have H : p.1≤Z := by simpa [sign,h] using hsign
          nlinarith
        · have H : ¬ p.1≤Z := by simpa [sign,h] using hsign
          nlinarith
      rw [e]
  simpa [S,T,card_sigma,card_product,wedges] using this

private lemma energy (A : Finset ℝ) (P : Finset Pt) :
    (chords A P)^2 ≤ A.card* ∑p∈P, ∑q∈P, wedges A p q := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => 1) (fun z => ∑p∈P, (row A p z).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans_eq ?_
  congr 1
  unfold wedges
  conv_lhs => simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]; simp only [mul_comm]

lemma chords_sq_bound (A : Finset ℝ) (P : Finset Pt) (hP : ∀p∈P, 0<p.2) (b : ℕ) (hb : 0<b) :
    (chords A P)^2 ≤ A.card * (P.card*(4*A.card) + 32*(P.card^2*(2*(A.card/b+1))*128 +
      (A.card/b+1)^2*((b^2)^129*b^2))) := by
  classical
  let C := (P×ˢP).filter fun c => up c.1 c.2
  let Y p q := if up p q then wedges A p q else 0
  have hY : ∑p∈P, ∑q∈P, Y p q = ∑c∈C, wedges A c.1 c.2 := by dsimp only [C]; rw [sum_filter,sum_product]
  have hC : ∀c∈C, 0<c.1.2 ∧ 0<c.2.2 ∧ up c.1 c.2 := by
    intro c hc; obtain ⟨h,hu⟩ := mem_filter.mp hc; exact ⟨hP _ (mem_product.mp h).1,hP _ (mem_product.mp h).2,hu⟩
  have hcc : C.card ≤ P.card^2 := (card_filter_le ..).trans_eq (by simp [sq])
  let M := P.card^2*(2*(A.card/b+1))*128 + (A.card/b+1)^2*((b^2)^129*b^2)
  have hYb : ∑p∈P, ∑q∈P, Y p q ≤ 16*M := calc
    _ = ∑c∈C, wedges A c.1 c.2 := hY
    _ ≤ ∑c∈C, ∑k : Key, (trace A c.1 c.2 k).card := sum_le_sum (fun c hc => wedges_trace A (hC c hc).1)
    _ = ∑k : Key, ∑c∈C, (trace A c.1 c.2 k).card := sum_comm
    _ ≤ ∑_k : Key, M := sum_le_sum (fun k _ => (grid_trace_sum_bound A C b hb hC k).trans (by dsimp [M]; gcongr))
    _ = 16*M := by simp [Key]
  have hYb' : ∑p∈P, ∑q∈P, Y q p ≤ 16*M := sum_comm.trans_le hYb
  have hW (p) (hp : p∈P) (q) : wedges A p q ≤ (if p=q then 4*A.card else 0)+Y p q+Y q p := by
    by_cases e : p=q
    · subst q; rw [if_pos rfl]; apply le_trans ?_ (by omega : (4*A.card) ≤ _); unfold wedges
      calc
        _ ≤ ∑_z∈A, 2*2 := sum_le_sum (fun z _ => Nat.mul_le_mul (row_le_two A (hP p hp) z) (row_le_two A (hP p hp) z))
        _ = _ := by simp; ring
    · have hu : up p q ∨ up q p := by
        rcases lt_trichotomy p.1 q.1 with h|h|h; exact Or.inl (Or.inl h); swap; exact Or.inr (Or.inl h)
        rcases lt_trichotomy p.2 q.2 with z|z|z
        · exact Or.inl (Or.inr ⟨h,z⟩)
        · exact (e (Prod.ext h z)).elim
        · exact Or.inr (Or.inr ⟨h.symm,z⟩)
      simp only [e,if_false,zero_add]; rcases hu with hu|hu
      · rw [show Y p q=wedges A p q from if_pos hu]; omega
      · rw [show Y q p=wedges A p q by simp [Y,hu,wedges_symm A q p]]; omega
  apply (energy A P).trans <| Nat.mul_le_mul_left _ ?_
  have H : ∑p∈P, ∑q∈P, wedges A p q ≤ ∑p∈P, ∑q∈P, ((if p=q then 4*A.card else 0)+Y p q+Y q p) :=
    sum_le_sum (fun p hp => sum_le_sum (fun q _ => hW p hp q))
  have hd : ∑p∈P, ∑q∈P, (if p=q then 4*A.card else 0) = P.card*(4*A.card) := by simp
  simp only [sum_add_distrib] at H
  rw [hd] at H; dsimp only [M] at hYb hYb'; omega

/-- Forms ready for use on translated/rotated configurations. -/
lemma chords_integer (A : Finset ℝ) (P : Finset Pt) (hp : ∀p∈P, 0<p.2) {n b : ℕ}
    (hn : 0<n) (hb : 0<b) (ha : A.card≤n) (hP : P.card≤n) :
    b*(chords A P)^2 ≤ 8192*n^4 + (b*(8196+128*((b^2)^129*b^2)))*n^3 := by
  let q := A.card/b+1
  let H := (b^2)^129*b^2
  have hq : q≤2*n := by have := Nat.div_le_self A.card b; omega
  have hqb : b*q≤n+b := by dsimp [q]; rw [Nat.mul_add,Nat.mul_one]; exact Nat.add_le_add_right ((Nat.mul_div_le ..).trans ha) _
  have h := chords_sq_bound A P hp b hb
  change (chords A P)^2 ≤ A.card*(P.card*(4*A.card)+32*(P.card^2*(2*q)*128+q^2*H)) at h
  calc
    _ ≤ b*(n*(n*(4*n)+32*(n^2*(2*q)*128+q^2*H))) := by exact Nat.mul_le_mul_left _ (h.trans (by gcongr))
    _ = b*4*n^3+8192*n^3*(b*q)+32*b*n*q^2*H := by ring
    _ ≤ b*4*n^3+8192*n^3*(n+b)+32*b*n*(2*n)^2*H := by gcongr
    _ = _ := by dsimp [H]; ring

open Filter Asymptotics

/-- Uniformity in *both* finite sets. No separation of the vertical coordinates is needed. -/
theorem uniform_chords {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℝ) (P : Finset Pt), A.card≤n → P.card≤n → (∀p∈P, 0<p.2) →
      (chords A P : ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨b,hb⟩ := exists_nat_gt (8193 / ε^2)
  have hbε : (8193:ℝ) < b*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hb
  have hbpos : (0:ℝ)<b := by nlinarith [sq_nonneg ε]
  let E := b*(8196+128*((b^2)^129*b^2))
  filter_upwards [eventually_ge_atTop E,eventually_ge_atTop 1] with n hN hn
  intro A P ha hP hp
  have H : b*(chords A P)^2≤8192*n^4+E*n^3 := chords_integer A P hp (by omega) (by exact_mod_cast hbpos) ha hP
  have H' : (b:ℝ)*(chords A P:ℝ)^2 ≤ 8192*(n:ℝ)^4+(E:ℝ)*(n:ℝ)^3 := by exact_mod_cast H
  have H'' : (b:ℝ)*(chords A P:ℝ)^2 ≤ (b:ℝ)*(ε*(n:ℝ)^2)^2 := calc
    _ ≤ 8192*(n:ℝ)^4+(n:ℝ)*(n:ℝ)^3 := H'.trans (by gcongr)
    _ = (8193:ℝ)*(n:ℝ)^4 := by ring
    _ ≤ ((b:ℝ)*ε^2)*(n:ℝ)^4 := by gcongr
    _ = _ := by ring
  have Hsq := (mul_le_mul_iff_of_pos_left hbpos).mp H''
  exact le_of_sq_le_sq Hsq (by positivity)

end Erdos104.LineQuartic
