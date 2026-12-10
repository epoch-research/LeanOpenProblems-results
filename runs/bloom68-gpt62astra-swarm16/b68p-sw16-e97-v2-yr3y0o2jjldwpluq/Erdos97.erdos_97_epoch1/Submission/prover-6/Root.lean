import Submission.ExactBox
import Submission.IntProof

/-! The 56 raw quadratic equations have a simultaneous root in the certified box. -/
namespace E97Cert
open scoped Matrix
private noncomputable def rm (a : Nat→Nat→ℤ) : Matrix (Fin 56) (Fin 56) ℝ := fun i j => a i j
private noncomputable def rv (b : Nat→ℤ) : Fin 56→ℝ := fun i => b i
private lemma rd (f g : Nat→ℤ) : (∑ i : Fin 56, (f i:ℝ)*(g i:ℝ))=(zdot f g:ℝ) := by
  rw [zdot_eq]; push_cast; rfl
private lemma ra (f : Nat→ℤ) : (∑ i : Fin 56, |(f i:ℝ)|) = (zsum (fun j => |f j|) 56:ℝ) := by
  rw [zsum_eq]; push_cast; rfl

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.style.setOption false
theorem root_exists : ∃ z : Fin 56 → ℝ,
    (∀ i, |z i-(C i:ℝ)/(2^96)|≤1/2^48) ∧ ∀ r,
    (∑ k, (H r k:ℝ)*z k)^2 + 3*(∑ k, (L r k:ℝ)*z k)^2=4 := by
  let D := (2:ℝ)^96; let R := (2:ℝ)^48; let V := (W:ℝ)
  have hpD : 0<D := by dsimp only [D]; positivity
  have hpR : 0<R := by dsimp only [R]; positivity
  have hpV : 0<V := by dsimp only [V]; exact_mod_cast hW
  let c : Fin 56 → ℝ := D⁻¹ • rv Cz
  let j := D⁻¹ • rm IJz; let k := (D/V) • rm Az; let f := (D^2)⁻¹ • rv IFz
  have ch (a : Nat→Nat→ℤ) (i:Fin 56) : (rm a *ᵥ c) i = (zdot (a i) Cz:ℝ) / D := by
    rw [show c = D⁻¹ • rv Cz from rfl,Matrix.mulVec_smul]; change D⁻¹*(∑ t : Fin 56, (a i t:ℝ)*(Cz t:ℝ)) = _; rw [rd]; ring
  have hJ (i t : Fin 56) : j i t = 2*(rm Hz *ᵥ c) i*rm Hz i t + 6*(rm Lz *ᵥ c) i*rm Lz i t := by
    rw [ch,ch]; change D⁻¹*(IJ i t:ℝ) = _
    have h : (IJ i t:ℝ)=2*(zdot (Hz i) Cz:ℝ)*(H i t:ℝ)+6*(zdot (Lz i) Cz:ℝ)*(L i t:ℝ) := by exact_mod_cast hIJ i t
    rw [h]; change _ = 2*((zdot (Hz i) Cz:ℝ)/D)*(H i t:ℝ)+6*((zdot (Lz i) Cz:ℝ)/D)*(L i t:ℝ); ring
  have hF (i : Fin 56) : f i = ((rm Hz *ᵥ c) i)^2 + 3*((rm Lz *ᵥ c) i)^2-4 := by
    rw [ch,ch]; change (D^2)⁻¹*(IF i:ℝ)=_
    have h : (IF i:ℝ)=(zdot (Hz i) Cz:ℝ)^2+3*(zdot (Lz i) Cz:ℝ)^2-4*D^2 := by dsimp only [D]; exact_mod_cast hIF i
    rw [h]; field_simp
  have hJK : j*k=1 := by
    ext i t; rw [Matrix.mul_apply, Matrix.one_apply]; have heq : (zdot (IJz i) (fun r => Az r t):ℝ) = (if i=t then V else 0) := by
      have ht:=hJA i t; dsimp only [V]; split_ifs with hh
      · rw [if_pos hh] at ht; exact_mod_cast ht
      · rw [if_neg hh] at ht; exact_mod_cast ht
    calc
      _ = D⁻¹*(D/V)*∑ r : Fin 56, (IJz i r:ℝ)*(Az r t:ℝ) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; change (D⁻¹* (IJz i r:ℝ))*((D/V)*(Az r t:ℝ)) = _; ring
      _ = _ := by rw [rd (IJz i) (fun r => Az r t),heq]; split_ifs <;> field_simp <;> ring
  have hh (i:Fin 56) : (∑ j, |rm Hz i j|)≤6 := by change (∑j : Fin 56, |(Hz i j:ℝ)|)≤6; rw [ra]; exact_mod_cast hrowH i
  have hl (i:Fin 56) : (∑ j, |rm Lz i j|)≤4 := by change (∑j : Fin 56, |(Lz i j:ℝ)|)≤4; rw [ra]; exact_mod_cast hrowL i
  have hk (i:Fin 56) : (∑ j, |k i j|) ≤ (2:ℝ)^37 := by
    change (∑ j : Fin 56, |(D/V)*(Az i j:ℝ)|) ≤ _
    simp_rw [abs_mul,abs_of_pos (div_pos hpD hpV)]; rw [←Finset.mul_sum,ra]
    have e : D * (zsum (fun j => |Az i j|) 56:ℝ) ≤ V*2^37 := by dsimp only [D,V]; exact_mod_cast hrowA i
    rw [div_mul_eq_mul_div, div_le_iff₀ hpV]; linarith
  have hb (i:Fin 56) : |(k *ᵥ f) i| ≤ (1/R)/2 := by
    change |∑ j : Fin 56, ((D/V)*(Az i j:ℝ))*((D^2)⁻¹*(IFz j:ℝ))| ≤ _
    have eq' : (∑ j : Fin 56, ((D/V)*(Az i j:ℝ))*((D^2)⁻¹*(IFz j:ℝ))) = (D*V)⁻¹*(zdot (Az i) IFz:ℝ) := by
      rw [←rd,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; field_simp
    rw [eq',abs_mul,abs_of_pos (inv_pos.mpr (mul_pos hpD hpV))]
    have e : 2*R*|(zdot (Az i) IFz:ℝ)|≤V*D := by dsimp only [R,V,D]; exact_mod_cast hAF i
    rw [inv_mul_eq_div, div_le_iff₀ (mul_pos hpD hpV), div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; nlinarith
  have sm : 4*(1/R)*2^37*(6^2+3*4^2) ≤ 1 := by dsimp only [R]; norm_num
  obtain ⟨z,hb0,eq0⟩:=E97Exact.root (rm Hz) (rm Lz) j k c f (1/R) (2^37) 6 4 4 (by positivity) (by norm_num) (by norm_num) (by norm_num) hJ hF hJK hh hl hk hb sm
  exact ⟨z,fun i => by have m := hb0 i; change |z i-D⁻¹*(C i:ℝ)| ≤ 1/R at m; simpa only [div_eq_inv_mul] using m, eq0⟩
end E97Cert
