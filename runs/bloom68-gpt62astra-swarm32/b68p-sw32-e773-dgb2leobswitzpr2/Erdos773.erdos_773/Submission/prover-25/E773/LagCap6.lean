import Submission.E773.AnchorCS6

/-! Exact removal of the zero physical lag with no sup bound on either free input.
There is also a uniform bound on all signed lags, before any Fourier expansion. -/
namespace E773
open Finset IntegerBox773
open scoped BigOperators
noncomputable section

private theorem d2uv (a : Ang) : (D a)^2 = (U a)^2 + (V a)^2 := by simp [D,U,V]; ring

private theorem copDU (a : Ang) (hc : IsCoprime (U a) (V a)) : IsCoprime (D a) (U a) := by
  obtain ⟨p,q,h⟩ := hc
  refine ⟨q^2 * D a, p^2*U a+2*p*q*V a-q^2*U a, ?_⟩
  calc
    _ = q^2*(D a)^2+(p^2 * U a + 2*p*q*V a-q^2*U a)*U a := by ring
    _ = (p*U a+q*V a)^2 := by rw [d2uv]; ring
    _ = 1 := by rw [h]; norm_num

private def gated (N : ℕ) (a : Ang) :=
  (planeSet N a.1 a.2).filter (fun t => t.2.1 ∈ pos N)

/-- D times the size of a fixed free-coordinate fiber is at most N+D, by injection
into the integer interval of length floor(N/D)+1, using the coprime plane congruence. -/
theorem planeGatedFiber6 (N : ℕ) (a : Ang) (hD : 0<D a) (hc : IsCoprime (U a) (V a)) (z : ℤ) :
    D a * (((gated N a).filter (fun t => t.2.2=z)).card:ℤ) ≤ N+D a := by
  classical
  let B := (gated N a).filter (fun t => t.2.2=z)
  have facts (t : Tr) (ht : t∈B) : D a*t.1 - U a*t.2.1 - V a*t.2.2 = 0 ∧
      t.2.1∈pos N ∧ t.2.2=z := by
    obtain ⟨ht,hz⟩ := mem_filter.mp ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    exact ⟨(mem_filter.mp ht).2,hp,hz⟩
  have hc' := copDU a hc
  have hcap : B.card ≤ (Icc 0 ((N:ℤ)/D a)).card := by
    apply card_le_card_of_injOn (fun t : Tr => t.2.1 / D a)
    · intro t ht
      obtain ⟨hl, hu⟩ := mem_Icc.mp (facts _ ht).2.1
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hD.le,Int.ediv_le_ediv hD hu⟩
    · intro t ht u hu heq
      obtain ⟨htp,_,htz⟩ := facts _ ht
      obtain ⟨hup,_,huz⟩ := facts _ hu
      change t.2.1 / D a = u.2.1 / D a at heq
      rw [htz] at htp; rw [huz] at hup
      have hdiv : D a ∣ u.2.1-t.2.1 := hc'.dvd_of_dvd_mul_left
        ⟨u.1-t.1, by linear_combination htp - hup⟩
      have hmod : t.2.1 % D a = u.2.1 % D a := Int.modEq_iff_dvd.mpr hdiv
      have he : t.2.1=u.2.1 := by
        rw [← Int.emod_add_mul_ediv t.2.1 (D a), hmod, heq, Int.emod_add_mul_ediv]
      have he' : t.1=u.1 := by apply mul_left_cancel₀ hD.ne'; rw [he] at htp; linarith
      exact Prod.ext he' (Prod.ext he (htz.trans huz.symm))
  have hnat : 0≤(N:ℤ)/D a := Int.ediv_nonneg (by positivity) hD.le
  rw [Int.card_Icc, sub_zero] at hcap
  have hcap' : (B.card:ℤ) ≤ (N:ℤ)/D a +1 := by
    have g : (B.card:ℤ) ≤ ((((N:ℤ)/D a+1).toNat:ℕ):ℤ) := by exact_mod_cast hcap
    rwa [Int.toNat_of_nonneg (by omega)] at g
  have hb := mul_le_mul_of_nonneg_left hcap' hD.le
  have ht := Int.mul_ediv_self_le (x:=(N:ℤ)) hD.ne'
  change D a * (B.card:ℤ) ≤ N+D a
  linarith

private def evalR (f₃ f₄ f₁ : RF) (t : Tr) : ℝ := f₃ t.1 * f₄ t.2.1 * f₁ t.2.2

private theorem lagPair (N : ℕ) (a : Ang) (k : ℤ) (f₃ f₄ f₁ : RF) :
    signedLag6 N a k f₃ f₄ f₁ = ((D a:ℝ)/(N:ℝ)^2)*∑ t ∈ planeSet N a.1 a.2,
      evalR f₃ f₄ f₁ t * evalR f₃ f₄ f₁ (sft a.1 a.2 k t) := by
  apply congrArg (fun s:ℝ => ((D a:ℝ)/(N:ℝ)^2)*s)
  apply sum_congr rfl; intro t _; simp [evalR,sft,dlt,D,U,V]; ring

private theorem lag0Sq (N : ℕ) (a : Ang) (f₃ f₄ f₁ : RF) :
    signedLag6 N a 0 f₃ f₄ f₁ = ((D a:ℝ)/(N:ℝ)^2)*∑ t ∈ planeSet N a.1 a.2,
      (evalR f₃ f₄ f₁ t)^2 := by simp [lagPair,sft,pow_two]

/-- Sharp zero-lag bound, with no sup hypothesis on f₁, and no f₂ in the bound. -/
theorem signedLagZero6 {N : ℕ} (hN : 0<N) (a : Ang) (hD : 0<D a) (hc : IsCoprime (U a) (V a))
    (f₃ f₄ f₁ : RF) (hf₄ : supp (pos N) f₄) (hb₃ : ∀ n, |f₃ n| ≤ 1) (hb₄ : ∀ n, |f₄ n| ≤ 1) :
    signedLag6 N a 0 f₃ f₄ f₁ ≤ (1+(D a:ℝ)/N)*l2sq N f₁ := by
  classical
  let S := gated N a
  let P := planeSet N a.1 a.2
  let R := evalR f₃ f₄ f₁
  have hmaps (t : Tr) (ht : t∈S) : t.2.2∈box N := by
    have ht' := (mem_filter.mp <| (mem_filter.mp ht).1).1
    exact (mem_product.mp (mem_product.mp ht').2).2
  have cut : ∑ t∈S,(R t)^2 = ∑ t∈P,(R t)^2 := by
    apply sum_subset (filter_subset _ _)
    intro t ht hn
    have nn : t.2.1∉pos N := fun ha => hn (mem_filter.mpr ⟨ht,ha⟩)
    simp [R,evalR,hf₄ _ nn]
  have dpos : 0<(D a:ℝ) := by exact_mod_cast hD
  have npos : 0<(N:ℝ) := by exact_mod_cast hN
  have single (n : ℤ) : (f₃ n)^2≤1 ∧ (f₄ n)^2≤1 := by
    constructor
    · nlinarith [sq_abs (f₃ n), sq_nonneg (1-|f₃ n|),mul_self_le_mul_self (abs_nonneg _) (hb₃ n)]
    · nlinarith [sq_abs (f₄ n), sq_nonneg (1-|f₄ n|),mul_self_le_mul_self (abs_nonneg _) (hb₄ n)]
  have pt (t : Tr) : R t ^2 ≤ (f₁ t.2.2)^2 := by
    simp only [R,evalR,mul_pow]; apply mul_le_of_le_one_left (sq_nonneg _)
    exact mul_le_one₀ (single _).1 (sq_nonneg _) (single _).2
  have hm : (D a:ℝ)*(∑ t∈P,(R t)^2) ≤ ((N:ℝ)+D a)*(∑ z∈box N,(f₁ z)^2) := by
    rw [←cut]
    calc
      _ ≤ (D a:ℝ)*(∑ t∈S,(f₁ t.2.2)^2) := mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => pt t)) dpos.le
      _ = ∑ z∈box N, (D a:ℝ)*(∑ t∈S with t.2.2=z,(f₁ t.2.2)^2) := by
        rw [← mul_sum, sum_fiberwise_of_maps_to hmaps]
      _ ≤ ∑ z∈box N, ((N:ℝ)+D a)*(f₁ z)^2 := by
        apply sum_le_sum; intro z _
        have h := planeGatedFiber6 N a hD hc z
        have h' : (D a:ℝ)*(((S.filter (fun t => t.2.2=z)).card):ℝ) ≤ (N:ℝ)+D a := by exact_mod_cast h
        have heq : (∑ t∈S with t.2.2=z, (f₁ t.2.2)^2)=
            ∑ _t∈S with _t.2.2=z,(f₁ z)^2 := by
          apply sum_congr rfl; intro t ht; rw [(mem_filter.mp ht).2]
        rw [heq,sum_const,nsmul_eq_mul,←mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
      _ = _ := (mul_sum ..).symm
  rw [lag0Sq]
  change _ ≤ (1+(D a:ℝ)/(N:ℝ))*((∑ z ∈ box N,(f₁ z)^2)/(N:ℝ))
  field_simp [npos.ne']; simpa [P,R,mul_comm,mul_assoc,mul_left_comm, add_comm] using hm

/-- The bivariate physical increment preserves the saturated plane and injects; support
kills any point leaving the coordinate box. This bound works for all signed inputs. -/
theorem absSignedLagLeZero6 (N : ℕ) (a : Ang) (k : ℤ) (f₃ f₄ f₁ : RF)
    (hf₃ : supp (pos N) f₃) (hf₄ : supp (pos N) f₄) (hf₁ : supp (pos N) f₁) :
    |signedLag6 N a k f₃ f₄ f₁| ≤ signedLag6 N a 0 f₃ f₄ f₁ := by
  classical
  let S := planeSet N a.1 a.2
  let R := evalR f₃ f₄ f₁
  let F := sft a.1 a.2 k
  have hpos : 0≤((D a:ℝ)/(N:ℝ)^2) := by simp [D]; positivity
  have inj : Set.InjOn F S := by
    intro t _ u _ heq
    simp only [F,sft,Prod.mk.injEq,add_left_inj] at heq
    exact Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)
  have shiftPlane (t : Tr) (ht : t∈S) : planeOK a.1 a.2 (F t) := by
    have hr := (mem_filter.mp ht).2
    simp only [planeOK,F,sft]
    linear_combination hr
  have hp (t : ℤ) (ht : t∈pos N) : t∈roots N := by
    obtain ⟨hl,hu⟩:=mem_Icc.mp ht; exact mem_Icc.mpr ⟨by omega,hu⟩
  have hz (u : Tr) (hu : u∈S.image F) (hn : u∉S) : R u=0 := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    by_cases h₁ : (F t).1∈pos N
    · by_cases h₂ : (F t).2.1∈pos N
      · have h₃ : (F t).2.2∉pos N := by
          intro h; exact hn <| mem_filter.mpr ⟨mem_product.mpr ⟨hp _ h₁, mem_product.mpr ⟨hp _ h₂,hp _ h⟩⟩,shiftPlane _ ht⟩
        simp [R,evalR,hf₁ _ h₃]
      · simp [R,evalR,hf₄ _ h₂]
    · simp [R,evalR,hf₃ _ h₁]
  have hshift : ∑ t∈S, (R (F t))^2 ≤ ∑ t∈S, (R t)^2 := calc
    _ = ∑ u∈S.image F,(R u)^2 := (sum_image inj).symm
    _ ≤ ∑ u∈S.image F∪S,(R u)^2 := sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; positivity)
    _ = _ := (sum_subset subset_union_right (by
      intro u hu hn; rw [hz _ ((mem_union.mp hu).resolve_right hn) hn]; norm_num)).symm
  have hab (r s : ℝ) : 2*|r*s|≤r^2+s^2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|r|-|s|),sq_abs r,sq_abs s]
  have hsum := sum_le_sum (s:=S) (fun t _ => hab (R t) (R (F t)))
  rw [←mul_sum, sum_add_distrib] at hsum
  rw [lagPair,lag0Sq,abs_mul,abs_of_nonneg hpos]; apply mul_le_mul_of_nonneg_left _ hpos
  change |∑ t∈S,R t*R (F t)| ≤ ∑ t∈S,R t^2
  exact le_trans (abs_sum_le_sum_abs _ _) (by linarith)

/-- Signed physical anchor law after removing k=0 without taking absolute values in
any physical sum. The two free functions need no l∞ control. -/
theorem anchorNonzero6 {N : ℕ} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (pos N) f₁) (hf₂ : supp (pos N) f₂)
    (hf₃ : supp (pos N) f₃) (hf₄ : supp (pos N) f₄)
    (hb₃ : ∀ n, |f₃ n|≤1) (hb₄ : ∀ n, |f₄ n|≤1) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₂ * (((D a:ℝ)/(N:ℝ)) *
      ((∑ k ∈ ((box (2*N)).filter (fun k => |D a*k|<(N:ℤ))).erase 0, signedLag6 N a k f₃ f₄ f₁) +
        (1+(D a:ℝ)/N)*l2sq N f₁)) := by
  classical
  have h0 := anchorCS6 hN a ha hc f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄
  have he := ha.1; have hd := lt_trans he ha.2
  have hD : 0<D a := by dsimp [D]; positivity
  have cf : (0:ℝ)≤(D a:ℝ)/N := by positivity
  have hh : 0≤l2sq N f₂ := by dsimp [l2sq,mean]; positivity
  have hmem : (0:ℤ)∈(box (2*N)).filter (fun k => |D a*k|<(N:ℤ)) := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by push_cast; omega,by positivity⟩,?_⟩
    simpa using hN
  refine h0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ cf) hh)
  rw [←sum_erase_add _ _ hmem]
  exact add_le_add_right (signedLagZero6 hN a hD hc f₃ f₄ f₁ hf₄ hb₃ hb₄) _

private theorem lagCard (N : ℕ) (a : Ang) (hD : 0<D a) :
    D a * (((box (2*N)).filter (fun k => |D a*k|<(N:ℤ))).card:ℤ) ≤ 2*N + D a := by
  classical
  let b := (N:ℤ)/D a
  let S := (box (2*N)).filter (fun k => |D a*k|<(N:ℤ))
  have hb : 0≤b := Int.ediv_nonneg (by positivity) hD.le
  have sub : S ⊆ Icc (-b) b := by
    intro k ht
    have g := (mem_filter.mp ht).2
    rw [abs_mul,abs_of_pos hD,mul_comm] at g
    have gg := (Int.le_ediv_iff_mul_le hD).2 g.le
    exact mem_Icc.mpr (abs_le.mp gg)
  have scc := card_le_card sub
  rw [Int.card_Icc] at scc
  have hcard : (S.card:ℤ) ≤ (b+1-(-b)) := by
    have hcast : (S.card:ℤ) ≤ ((b+1-(-b)).toNat:ℤ) := by exact_mod_cast scc
    rwa [Int.toNat_of_nonneg (by omega)] at hcast
  have hprod := mul_le_mul_of_nonneg_left hcard hD.le
  have hdiv : D a*b ≤ N := Int.mul_ediv_self_le hD.ne'
  change D a*(S.card:ℤ)≤ 2*N + D a
  linarith

/-- Uniform angular trim bound, obtained without any sup cost at the two free slots.
The factor stays ≤6 when D≤N. -/
theorem formSqUniform6 {N : ℕ} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (pos N) f₁) (hf₂ : supp (pos N) f₂)
    (hf₃ : supp (pos N) f₃) (hf₄ : supp (pos N) f₄)
    (hb₃ : ∀ n, |f₃ n|≤1) (hb₄ : ∀ n, |f₄ n|≤1) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₂ * ((2+(D a:ℝ)/N) * ((1+(D a:ℝ)/N) * l2sq N f₁)) := by
  classical
  let S := (box (2*N)).filter (fun k => |D a*k|<(N:ℤ))
  let B := (1+(D a:ℝ)/N)*l2sq N f₁
  have he := ha.1; have hd := lt_trans he ha.2
  have hD : 0<D a := by dsimp [D]; positivity
  have cf : (0:ℝ)≤(D a:ℝ)/N := by positivity
  have hh (f : RF) : 0≤l2sq N f := by dsimp [l2sq,mean]; positivity
  have hb : 0≤B := mul_nonneg (by linarith) (hh _)
  have ub : ∑ k∈S,signedLag6 N a k f₃ f₄ f₁ ≤ ∑ _k∈S,B := by
    apply sum_le_sum; intro k _
    exact (le_abs_self _).trans ((absSignedLagLeZero6 N a k f₃ f₄ f₁ hf₃ hf₄ hf₁).trans
      (signedLagZero6 hN a hD hc f₃ f₄ f₁ hf₄ hb₃ hb₄))
  rw [sum_const,nsmul_eq_mul] at ub
  have ct : (D a:ℝ)*(S.card:ℝ) ≤ 2*(N:ℝ)+D a := by exact_mod_cast lagCard N a hD
  have cp : (D a:ℝ)/N * (S.card:ℝ) ≤ 2+(D a:ℝ)/N := by
    have hp : 0<(N:ℝ) := by exact_mod_cast hN
    field_simp [hp.ne']; simpa [mul_comm] using ct
  refine (anchorCS6 hN a ha hc f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄).trans (mul_le_mul_of_nonneg_left ?_ (hh _))
  have up := mul_le_mul_of_nonneg_left ub cf
  rw [←mul_assoc] at up
  exact up.trans (mul_le_mul_of_nonneg_right cp hb)

end
end E773
#print axioms E773.planeGatedFiber6
#print axioms E773.signedLagZero6
#print axioms E773.absSignedLagLeZero6
#print axioms E773.anchorNonzero6
#print axioms E773.formSqUniform6
