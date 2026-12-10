import Submission.E773.Recurrence20
import Submission.E773.RayMatch20
import Submission.E773.RayTime20

/-!
# Enlargement by a single affine frequency ray

Align an old cloud with a newly supplied ray using a block of common old-list
residuals. A small-denominator return adjusts the old slope only slightly on
the old time scale, and aligns it *exactly* with the slope of the entire ray.
The two horizontal counts then multiply up to the time-domain multiplicity.
-/

set_option maxHeartbeats 2000000

namespace E773.Ray

open scoped Classical Pointwise
open Finset

/-- A sharp affine ray: the frequency fit has width `K/P` even when its base `g`
is large. This is only required at a dense set of distinct scalar indices. -/
def affineRay (P M K g Q : ℕ) (θ b : T) (Y : Finset Plane) : Prop :=
  ∃ C : Finset ℤ, C ⊆ Icc 1 ((K*M : ℕ):ℤ) ∧ M ≤ K * C.card ∧
    ∃ x : ℤ → T, ∀ e ∈ C, ((g:ℤ)*e, x e) ∈ Y ∧
      ‖(Q:ℤ) • x e - e • θ - b‖ ≤ (K:ℝ)/P

/-- Local old-slope cover of a carrier, as furnished by time-fiber packing. -/
def localList (P R K m : ℕ) (α : T) (Y : Finset Plane) : Prop :=
  ∀ s : ℤ, ∃ B : Finset T, B.card ≤ K ∧ ∀ z ∈ Y, z.1 ∈ Icc s (s+(R:ℤ)) →
    ∃ b ∈ B, ‖(m:ℤ) • z.2 - z.1 • α - b‖ ≤ (K:ℝ)/P

private lemma small_lift (x : T) : ∃ r : ℝ, (r : T) = x ∧ |r| = ‖x‖ := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨t - round t, ?_, UnitAddCircle.norm_eq.symm⟩
  have h : (↑(round t : ℝ) : T) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨round t, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_sub, h, sub_zero]

private lemma norm_nat_zsmul (n : ℕ) (x : T) : ‖(n:ℤ) • x‖ ≤ (n:ℝ)*‖x‖ := by
  simpa only [natCast_zsmul] using (norm_nsmul_le (a:=x) (n:=n))

private lemma norm_shear_le (h : ℤ) (u : ℝ) (g : ℕ) :
    ‖h • ((u/(g:ℝ) : ℝ) : T)‖ ≤ |(h:ℝ)| * (|u| / g) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  calc
    ‖((h * (u/(g:ℝ)) : ℝ) : T)‖ ≤ |(h:ℝ)*(u/g)| := by
      rw [UnitAddCircle.norm_eq]
      simpa using round_le ((h:ℝ)*(u/g)) 0
    _ = _ := by simp only [abs_mul, abs_div, Nat.abs_cast]

/-- Exact slope equality on the new ray, after lifting the short return and
spreading it over the stride. No inverse of an integer in the circle is used. -/
private lemma new_slope {g m Q q : ℕ} (hg : 0<g) (θ α : T) (u : ℝ)
    (hu : (u:T) = (q:ℤ) • ((m:ℤ) • θ - ((Q:ℤ)*g) • α)) :
    (g:ℤ) • (((q:ℤ)*Q) • α + ((u/(g:ℝ):ℝ):T)) = ((q:ℤ)*m) • θ := by
  have hg0 : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hh : (g:ℤ) • ((u/(g:ℝ):ℝ):T) = (u:T) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]
    congr 1
    field_simp
  rw [smul_add, hh, hu]
  module

/-- One polynomial-loss enlargement, valid for arbitrary finite carriers. A
choice `J=R/g` satisfies both scale inequalities on `J` when `g≤R`.
The full-length carrier only needs the local old-slope list cover; it need not
be a progression or a subgroup. -/
theorem enlarge_ray {P M R K g J n m Q : ℕ} {X Y : Finset Plane} {α b₀ θ b : T}
    (hK : 2 ≤ K) (hg : 0 < g) (hgR : g ≤ R) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hmK : m ≤ K) (hQ : 1 ≤ Q) (hQK : Q ≤ K)
    (hJ : 4*K^4 ≤ J) (hJM : J ≤ M) (hJR : g*J ≤ R) (hRJ : R ≤ 2*g*J)
    (hP : 24*K^10 ≤ P) (hbase : n*R ≤ K*g*M) (hupper : g*M ≤ K*(n*R))
    (hold : cloud P R K m α b₀ X) (hray : affineRay P M K g Q θ b Y)
    (hlist : localList P R K m α Y) :
    ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ K^20 ∧ ∃ α' b' : T, cloud P (n*R) (K^20) m' α' b' (X+Y) := by
  classical
  obtain ⟨S,hSX,hSc,hS⟩ := hold
  obtain ⟨C,hC,hCc,x,hx⟩ := hray
  have hk1 : 1 ≤ K := by omega
  have hk0 : 0 < K := by omega
  have hk1r : (1:ℝ) ≤ K := by exact_mod_cast hk1
  have hk2r : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hJp : 0 < J := lt_of_lt_of_le (by positivity : 0 < 4*K^4) hJ
  have hPp : 0 < P := lt_of_lt_of_le (by positivity : 0 < 24*K^10) hP
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have hJ' : 0 < (J:ℝ) := by exact_mod_cast hJp
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hPp
  obtain ⟨s,E,hEC,hEI,hEd,c,hEc⟩ := exists_matched_ray_block (eps:=(K:ℝ)/P) (g:=g) (J:=J) (R:=R) (K:=K) (M:=M) C
    (fun e => (m:ℤ) • x e - ((g:ℤ)*e) • α) hC hJp hJM hg hJR hK hCc
    (fun s => by
      obtain ⟨B,hB,h⟩ := hlist s
      exact ⟨B,hB,fun e he ht => h ((g:ℤ)*e,x e) (hx e he).1 ht⟩)
  let t := (m:ℤ) • θ - ((Q:ℤ)*g) • α
  let eps := 2*(K:ℝ)^2/P
  have hpz : 0 ≤ eps := by positivity
  have hh (e : ℤ) (he : e ∈ E) : ‖e • t - ((Q:ℤ) • c - (m:ℤ) • b)‖ ≤ eps := calc
    _ = ‖(Q:ℤ) • ((m:ℤ) • x e - ((g:ℤ)*e) • α - c) -
        (m:ℤ) • ((Q:ℤ) • x e - e • θ - b)‖ := by dsimp [t]; congr 1; module
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (Q:ℝ) * ((K:ℝ)/P) + (m:ℝ) * ((K:ℝ)/P) := add_le_add
      ((norm_nat_zsmul ..).trans (mul_le_mul_of_nonneg_left (hEc e he) (by positivity)))
      ((norm_nat_zsmul ..).trans (mul_le_mul_of_nonneg_left (hx e (hEC he)).2 (by positivity)))
    _ ≤ (K:ℝ)*((K:ℝ)/P)+(K:ℝ)*((K:ℝ)/P) := add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hQK) (by positivity))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hmK) (by positivity))
    _ = eps := by dsimp [eps]; ring
  have hspace : 12 * ((K^4 : ℕ):ℝ)^2 * eps ≤ 1 := by
    have h : 24 * (K:ℝ)^10 ≤ P := by exact_mod_cast hP
    dsimp [eps]; push_cast
    field_simp; nlinarith only [h]
  obtain ⟨q,hq1,hq,hu0⟩ := finite_bohr_return_explicit (one_le_pow₀ hk1 : 1 ≤ K^4) hJ hEI hEd hpz hspace hh
  obtain ⟨u,hu,huabs⟩ := small_lift ((q:ℤ) • t)
  have hu' : |u| ≤ 48*(K:ℝ)^10 / ((P:ℝ)*J) := calc
    |u| = ‖q • t‖ := huabs.trans (by rw [natCast_zsmul])
    _ ≤ 24*((K^4:ℕ):ℝ)^2*eps/J := hu0
    _ = _ := by dsimp [eps]; push_cast; ring
  let m' := q*Q*m
  let α' := (((q:ℤ)*Q) • α + ((u/(g:ℝ):ℝ):T))
  let b' := ((q:ℤ)*Q) • b₀ + ((q:ℤ)*m) • b
  have hα' : (g:ℤ) • α' = ((q:ℤ)*m) • θ := new_slope hg θ α u hu
  have hqQ : q*Q ≤ 2*K^5 := (Nat.mul_le_mul hq hQK).trans_eq (by ring)
  have hqm : q*m ≤ 2*K^5 := (Nat.mul_le_mul hq hmK).trans_eq (by ring)
  have hcost : q*Q*m ≤ K^20 := calc
    _ ≤ 2*K^5*K := Nat.mul_le_mul hqQ hmK
    _ ≤ K*K^5*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    _ = K^7 := by ring
    _ ≤ K^20 := pow_le_pow_right₀ hk1 (by decide)
  refine ⟨m', Nat.mul_pos (Nat.mul_pos hq1 hQ) hm, hcost, α', b',
    S + C.image (fun e => ((g:ℤ)*e, x e)),
    Finset.add_subset_add hSX (Finset.image_subset_iff.mpr (fun e he => (hx e he).1)), ?_, ?_⟩
  · exact (timeCard_add_ray S C x hK hg hgR hSc (fun z hz => (hS z hz).1) hCc hbase).trans
      (Nat.mul_le_mul_right _ (pow_le_pow_right₀ hk1 (by decide : 6 ≤ 20)))
  intro z hz
  obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hvtime,hvres⟩ := hS v hv
  obtain ⟨heL,heU⟩ := mem_Icc.mp (hC he)
  have hepos : 0 ≤ e := by omega
  constructor
  · change |v.1+(g:ℤ)*e| ≤ ((K^20*(n*R):ℕ):ℤ)
    have hge : (g:ℤ)*e ≤ ((K*(g*M):ℕ):ℤ) := calc
      _ ≤ (g:ℤ)*((K*M:ℕ):ℤ) := mul_le_mul_of_nonneg_left heU (by positivity)
      _ = _ := by push_cast; ring
    have hsum : K*R + K*(g*M) ≤ K^20*(n*R) := calc
      _ ≤ K*(n*R)+K*(K*(n*R)) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right R hn))
        (Nat.mul_le_mul_left _ hupper)
      _ = (K+K^2)*(n*R) := by ring
      _ ≤ K^20*(n*R) := by
        apply Nat.mul_le_mul_right
        calc
          K+K^2 ≤ K^2 + K^2 := Nat.add_le_add_right (by simpa using pow_le_pow_right₀ hk1 (by decide : 1≤2)) _
          _ ≤ K*(K^2) := by rw [← two_mul]; exact Nat.mul_le_mul_right _ hK
          _ = K^3 := by ring
          _ ≤ K^20 := pow_le_pow_right₀ hk1 (by decide)
    have hgeabs : |(g:ℤ)*e| ≤ ((K*(g*M):ℕ):ℤ) := by
      rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg g) hepos)]
      exact hge
    exact (abs_add_le ..).trans ((add_le_add hvtime hgeabs).trans (by exact_mod_cast hsum))
  · have hsum : (m':ℤ) • (v.2+x e) - (v.1+(g:ℤ)*e) • α' - b' =
        ((q*Q:ℕ):ℤ) • ((m:ℤ) • v.2 - v.1 • α - b₀) - v.1 • ((u/(g:ℝ):ℝ):T) +
        ((q*m:ℕ):ℤ) • ((Q:ℤ) • x e - e • θ - b) := by
      dsimp only [b',m']; push_cast
      rw [add_smul, mul_comm (g:ℤ) e, mul_smul e (g:ℤ) α', hα']
      dsimp only [α']; module
    change ‖(m':ℤ) • (v.2+x e) - (v.1+(g:ℤ)*e) • α' - b'‖ ≤ ((K^20:ℕ):ℝ)/P
    rw [hsum]
    have hqQr : (q*Q:ℕ) ≤ 2*K^5 := hqQ
    have hqQle : ((q*Q:ℕ):ℝ) ≤ 2*(K:ℝ)^5 := by exact_mod_cast hqQr
    have hqmle : ((q*m:ℕ):ℝ) ≤ 2*(K:ℝ)^5 := by exact_mod_cast hqm
    have hvt : |(v.1:ℝ)| ≤ (K:ℝ)*R := by exact_mod_cast hvtime
    have hsh : ‖v.1 • ((u/(g:ℝ):ℝ):T)‖ ≤ 96*(K:ℝ)^11/P := calc
      _ ≤ |(v.1:ℝ)| * (|u|/g) := norm_shear_le ..
      _ ≤ ((K:ℝ)*R) * ((48*(K:ℝ)^10/((P:ℝ)*J))/g) :=
        mul_le_mul hvt (div_le_div_of_nonneg_right hu' hg'.le) (by positivity) (by positivity)
      _ ≤ ((K:ℝ)*(2*g*J)) * ((48*(K:ℝ)^10/((P:ℝ)*J))/g) := by
        gcongr; exact_mod_cast hRJ
      _ = _ := by field_simp; ring
    have hlead : 2*(K:ℝ)^5*((K:ℝ)/P) + 96*(K:ℝ)^11/P + 2*(K:ℝ)^5*((K:ℝ)/P) ≤ ((K^20:ℕ):ℝ)/P := by
      have hpow := pow_le_pow_right₀ hk1r (by decide : 6≤11)
      have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hk2r 9
      push_cast
      rw [show 2*(K:ℝ)^5*(K/P) + 96*(K:ℝ)^11/P + 2*(K:ℝ)^5*(K/P) =
        (4*(K:ℝ)^6+96*(K:ℝ)^11)/P by ring]
      apply div_le_div_of_nonneg_right _ hP'.le
      nlinarith only [hpow, mul_le_mul_of_nonneg_right (show (100:ℝ) ≤ (K:ℝ)^9 by linarith only [hb]) (pow_nonneg (Nat.cast_nonneg K) (11:ℕ))]
    apply le_trans _ hlead
    exact (norm_add_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add ((norm_nat_zsmul ..).trans
        (mul_le_mul hqQle hvres (norm_nonneg _) (by positivity))) hsh))
      ((norm_nat_zsmul ..).trans (mul_le_mul hqmle (hx e he).2 (norm_nonneg _) (by positivity))))

end E773.Ray
