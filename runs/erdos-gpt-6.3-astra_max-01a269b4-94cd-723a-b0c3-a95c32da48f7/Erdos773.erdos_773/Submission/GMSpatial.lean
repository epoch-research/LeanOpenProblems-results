import Submission.GMForm
import Submission.GMAngular
import Submission.GMConform
import Submission.GMQuad
import Submission.GMFejer
import Submission.GMAlong
import Submission.GMOrbit

/-! # Spatial Gram and mean identities

Separate the input lattice into a real and a modular grid. Simultaneous
rotation is harmless on the real grid and turns the angular dependence
into a correlation, to which the orbital Gram identity applies.
-/

noncomputable section
namespace E773.GM
open Filter Finset

section
variable {m : ℕ} [NeZero m]

private theorem realProj_eq (n J : ℕ) (A : Leaf m) :
    mixGrid n (realProj J A) = (J:ℂ)⁻¹ * ∑ k ∈ range J,
      grid n (fun x => GU.avgPairs m (A (root J k * x))) := by
  simp only [realProj, mixGrid, grid, lattice, GU.avgPairs, circ, div_eq_inv_mul, mul_sum]
  rw [sum_comm (s := range J)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun s _ => by ac_rfl

private theorem proj_eq (n J : ℕ) (A : Leaf m) :
    mixGrid n (proj J A) = mixGrid n (realProj J A) := by
  simp only [mixGrid,proj,avgPairs_modProj]

private def twist (A B : Leaf m) (p : ZZ) : Leaf m := fun x s =>
  let t := GU.ofInt m p
  A x (GU.mul s (GU.bar t)) * star (B (polar p * x) (GU.mul s t))

omit [NeZero m] in
private theorem orbit_eq (A B : Leaf m) (p : ZZ) (J : ℕ) :
    orbital J A B p = realProj J (twist A B p) := by
  funext x s
  simp only [orbital, circCorr, realProj, twist, mul_assoc]

omit [NeZero m] in
private theorem twist_band {r : ℕ} {K L : ℝ} {A B : Leaf m} {p : ZZ} (hr : 0 < r)
    (ha : Band r 13000 K A) (hb : Band r 13000 L B) (hp : p ∈ shell r) :
    Band r 13000 (2*K*L) (twist A B p) := by
  refine ⟨(ha.prod hb).1, fun s => ?_⟩
  exact (ha.2 _).mul_conj ((hb.2 _).rotate (norm_polar hr hp))
    (zero_le_one.trans ha.1) (zero_le_one.trans hb.1) (by positivity)

omit [NeZero m] in
private theorem bil_eq {r : ℕ} (hr : 0 < r) (n : ℕ) (W : ZZ → ℝ) (A B : Leaf m) :
    bil r n W (evalGrid n A) (evalGrid n B) =
      ∑ p ∈ shell r, ((W p:ℂ) * (atom p:ℂ)) *
        ((‖star (emb p)‖:ℂ)^2 * sample n (star (emb p)) (twist A B p)) := by
  unfold bil
  refine sum_congr rfl fun p hp => ?_
  have ep : 0 < ‖emb p‖ := lt_of_lt_of_le (by positivity : 0 < (r:ℝ)) (norm_shell hp).1
  have ep' : (‖emb p‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ep.ne'
  have ez : star (emb p) ≠ 0 := star_ne_zero.mpr (norm_pos_iff.mp ep)
  rw [norm_star, atom, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, one_div,
    mul_assoc (W p:ℂ), inv_mul_cancel_left₀ (pow_ne_zero _ ep')]
  apply congrArg ((W p:ℂ) * ·)
  unfold sample
  apply congrArg (lattice n)
  funext a
  have hv : polar p * (star (emb p) * plane n a) = emb p * plane n a := by
    rw [polar, ← mul_assoc, div_mul_cancel₀ _ ez]
  simp only [evalGrid, twist, plane_left, plane_right, hv, GU.mul_bar_ofInt, GU.mul_ofInt]
  rfl

end

variable [Scale]

section
variable {m : ℕ → ℕ} [∀ i, NeZero (m i)] {A B : ∀ i, Leaf (m i)}

private theorem realProj_close (ha : Nice 13000 A) :
    Close (fun i => mixGrid (N i) (A i))
      (fun i => mixGrid (N i) (realProj ((R i)^40000) (A i))) := by
  let J i := (R i)^40000
  have hj : ∀ᶠ i in U, 0 < J i := R_pos.mono fun _ h => pow_pos h _
  have he : Close (fun i => (J i:ℂ)⁻¹ * ∑ _k ∈ range (J i), mixGrid (N i) (A i))
      (fun i => mixGrid (N i) (A i)) := by
    apply Close.of_ev
    filter_upwards [hj] with i hi
    rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hi.ne')]
  apply Close.symm
  refine Close.trans ?_ he
  simp only [realProj_eq]
  apply Close.avg (fun i => range (J i)) (fun i => (J i:ℂ)⁻¹)
  · convert mild_one using 1; to_ev
    filter_upwards [hj] with i hi
    rw [norm_inv,Complex.norm_natCast,card_range,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hi.ne')]
  intro k _
  obtain ⟨K,hK,hA⟩ := ha.mono (by decide : 13000 ≤ 15000)
  have h := conform (fun i => root (J i) (k i)) K (fun i x => GU.avgPairs (m i) (A i x)) hK
    (R_pos.mono fun i hi => by
      rw [norm_root]; exact ⟨le_rfl,one_le_pow₀ (by exact_mod_cast hi)⟩)
    (hA.mono fun _ hi => hi.avg)
  simp only [norm_root,Complex.ofReal_one,one_pow,one_mul] at h; exact h

private theorem eval_close (hm : Mild (vn m)) (ha : Nice 13000 A) :
    Close (fun i => lattice (N i) (evalGrid (N i) (A i)))
      (fun i => mixGrid (N i) (A i)) := by
  have h := quadrature conform m A (fun _ => 1) hm (ha.mono (by decide)) (R_pos.mono fun i hi => by
    rw [norm_one]; exact ⟨le_rfl,one_le_pow₀ (by exact_mod_cast hi)⟩)
  simp only [norm_one,Complex.ofReal_one,one_pow,one_mul,sample] at h; exact h

private theorem orbit_close (hm : Mild (vn m)) (ha : Nice 13000 A) (hb : Nice 13000 B)
    (p : ℕ → ZZ) (hp : ∀ᶠ i in U, p i ∈ shell (R i)) :
    Close (fun i => (‖star (emb (p i))‖:ℂ)^2 *
      sample (N i) (star (emb (p i))) (twist (A i) (B i) (p i)))
      (fun i => mixGrid (N i) (orbital ((R i)^40000) (A i) (B i) (p i))) := by
  have ht : Nice 13000 (fun i => twist (A i) (B i) (p i)) := by
    obtain ⟨K,hK,hA⟩ := ha
    obtain ⟨L,hL,hB⟩ := hb
    refine ⟨fun i => 2*K i*L i, ((mild_num 2).mul hK).mul hL,?_⟩
    filter_upwards [R_pos,hA,hB,hp] with i hr hi hj hx
    exact twist_band hr hi hj hx
  simp_rw [orbit_eq]
  refine (quadrature conform m _ _ hm (ht.mono (by decide)) ?_).trans (realProj_close ht)
  filter_upwards [R_atTop 4,hp] with i hr hx
  obtain ⟨hl,hu⟩ := norm_shell hx
  have hr' : (4:ℝ) ≤ R i := by exact_mod_cast hr
  rw [norm_star]
  exact ⟨le_trans (by linarith : (1:ℝ) ≤ R i) hl,hu.trans (by nlinarith)⟩

end

theorem spatialMean : SpatialMean := by
  intro m _ A hm ha
  refine (eval_close hm ha).trans ((realProj_close ha).trans ?_)
  exact (Close.of_ev (.of_forall fun _ => (proj_eq _ _ _).symm)).trans
    (eval_close hm ha.proj).symm

theorem spatialGram {W : Weights} (hw : BddW W) (ha : Angular W) : SpatialGram W := by
  intro m _ A B hm hA hB
  have ho := orbitalGram (along hw ha fejer normalization) modular m A B hm hA hB
  refine Close.trans ?_ (ho.trans (eval_close hm (hA.proj.prod hB.proj)).symm)
  refine Close.trans (Close.of_ev <| R_pos.mono fun i hr => bil_eq hr _ _ _ _) ?_
  exact Close.weighted _ _ (mild_mass hw normalization) (orbit_close hm hA hB)

end E773.GM
