import Submission.RayHost773
import Submission.SquareDiffCount773

/-! # From two fixed square-minor rows to simultaneous integer rays

All horizontal coordinates and dilations are integers. The two hosts may be
unrelated. `Row` records the three phase choices for one row and one base;
only the two signs at the *same* index must have the same parameter `theta`.
No coherent real lifts or division in the circle are used.
-/

namespace Erdos773.RowRays

open Finset RayHost
open scoped Pointwise

abbrev Phase := UnitAddCircle
abbrev Host := Finset (ℤ × Phase)

/-- `s` and `t` stand for the two row squares. -/
def L (s t : ℤ) : ℤ := 2 * (s - t)

structure Row where
  theta : ℕ → Phase
  plus : ℕ → Phase
  minus : ℕ → Phase
  deriving Nonempty

/-- Actual aligned points at every successful `n` for this row and this base. -/
structure Aligned (Yp Ym : Host) (s a : ℤ) (S : Finset ℕ) (w : ℝ) (p : Row) : Prop where
  plus_mem : ∀ n ∈ S, ((s + sqZ n) * a, p.plus n) ∈ Yp
  minus_mem : ∀ n ∈ S, ((s - sqZ n) * a, p.minus n) ∈ Ym
  plus_err : ∀ n ∈ S, ‖p.plus n - (s + sqZ n) • p.theta n‖ ≤ w
  minus_err : ∀ n ∈ S, ‖p.minus n - (s - sqZ n) • p.theta n‖ ≤ w

/-- Package pointwise existential witnesses. The common phase is chosen only
*after* `n` (as well as the row and the base); no phase choice off `S` matters. -/
theorem exists_aligned_iff {Yp Ym : Host} {s a : ℤ} {S : Finset ℕ} {w : ℝ} :
    (∃ p : Row, Aligned Yp Ym s a S w p) ↔ ∀ n ∈ S, ∃ θ : Phase,
      (∃ y : Phase, ((s+sqZ n)*a,y) ∈ Yp ∧ ‖y-(s+sqZ n) • θ‖ ≤ w) ∧
      (∃ z : Phase, ((s-sqZ n)*a,z) ∈ Ym ∧ ‖z-(s-sqZ n) • θ‖ ≤ w) := by
  classical
  constructor
  · rintro ⟨p,hp⟩ n hn
    exact ⟨p.theta n,⟨p.plus n,hp.plus_mem n hn,hp.plus_err n hn⟩,
      ⟨p.minus n,hp.minus_mem n hn,hp.minus_err n hn⟩⟩
  · intro h
    choose! θ h₁ h₂ using h
    choose! y hy ey using h₁
    choose! z hz ez using h₂
    exact ⟨⟨θ,y,z⟩,hy,hz,ey,ez⟩

/-- Doubling and horizontal multiplicity for *one* host. -/
structure SmallHost (Y : Host) (K : ℕ) : Prop where
  doubling : (Y + Y).card ≤ K * Y.card
  fiber : ∀ h, (vertFiber Y h).card ≤ K

theorem SmallHost.card_W {Y : Host} {K : ℕ} (h : SmallHost Y K) (hK : 0 < K)
    (j : ℕ) (u : ℤ) : (vertFiber (W Y j) u).card ≤ K^(j+j+2) :=
  card_vertFiber_sumdiff_le_pow hK h.doubling h.fiber j j u

/-- The signed differences take these two exact values throughout `T`. -/
def Pinned (p q : Row) (P Q : Phase) (T : Finset ℕ) : Prop :=
  ∀ n ∈ T, p.plus n - q.plus n = P ∧ p.minus n - q.minus n = Q

private theorem sub_mem_fiber {Y : Host} {b c h : ℤ} {x y : Phase}
    (hx : (b,x) ∈ Y) (hy : (c,y) ∈ Y) (he : b - c = h) :
    x - y ∈ vertFiber (W Y 1) h := by
  rw [mem_vertFiber, W_one, ← he]
  exact sub_mem_sub hx hy

/-- Joint pigeonhole at the common lag `(s-t)*a`, using only the two separate
fiber sizes. It fixes actual vertical differences, not rounded approximations. -/
theorem pin_differences {Yp Ym : Host} {s t a : ℤ} {S : Finset ℕ} {w : ℝ} {p q : Row}
    (hp : Aligned Yp Ym s a S w p) (hq : Aligned Yp Ym t a S w q) (hne : S.Nonempty) :
    ∃ P ∈ vertFiber (W Yp 1) ((s-t)*a), ∃ Q ∈ vertFiber (W Ym 1) ((s-t)*a),
      ∃ T ⊆ S, S.card ≤ ((vertFiber (W Yp 1) ((s-t)*a)).card *
        (vertFiber (W Ym 1) ((s-t)*a)).card) * T.card ∧ Pinned p q P Q T := by
  classical
  let F := vertFiber (W Yp 1) ((s-t)*a) ×ˢ vertFiber (W Ym 1) ((s-t)*a)
  let f (n : ℕ) := (p.plus n - q.plus n, p.minus n - q.minus n)
  have hm : Set.MapsTo f S F := by
    intro n hn
    exact mem_product.mpr ⟨sub_mem_fiber (hp.plus_mem n hn) (hq.plus_mem n hn) (by ring),
      sub_mem_fiber (hp.minus_mem n hn) (hq.minus_mem n hn) (by ring)⟩
  obtain ⟨n,hn⟩ := hne
  obtain ⟨⟨P,Q⟩,hPQ,hcard⟩ := exists_popular_fiber S F f ⟨f n, hm hn⟩ hm
  refine ⟨P,(mem_product.mp hPQ).1,Q,(mem_product.mp hPQ).2,S.filter (fun i => f i = (P,Q)),filter_subset ..,?_,?_⟩
  · simpa only [F, card_product] using hcard
  · intro i hi
    exact Prod.mk.inj (mem_filter.mp hi).2

/-- Constants from the two pinned values (they may depend on the base). -/
noncomputable def A (P Q : Phase) : Phase := P + Q
noncomputable def B (P Q : Phase) : Phase := P - Q
noncomputable def E (t : ℤ) (P Q : Phase) : Phase := (-t) • B P Q

noncomputable def psi (s t : ℤ) (A₀ : Phase) (p : Row) (n : ℕ) : Phase :=
  L s t • p.theta n - A₀

noncomputable def Uplus (s t : ℤ) (A₀ E₀ : Phase) (p : Row) (n : ℕ) : Phase :=
  L s t • p.plus n - (s + sqZ n) • A₀ - E₀

noncomputable def Uminus (s t : ℤ) (A₀ E₀ : Phase) (p : Row) (n : ℕ) : Phase :=
  L s t • p.minus n - (s - sqZ n) • A₀ + E₀

/-- Adding/subtracting the two difference equations, with error `4w` and no
coherence assumption on the row phases. -/
theorem pin_equations {Yp Ym : Host} {s t a : ℤ} {S : Finset ℕ} {w : ℝ} {p q : Row}
    (hp : Aligned Yp Ym s a S w p) (hq : Aligned Yp Ym t a S w q) {n : ℕ} (hn : n ∈ S)
    {P Q : Phase} (hP : p.plus n - q.plus n = P) (hQ : p.minus n - q.minus n = Q) :
    ‖(2*s) • p.theta n - (2*t) • q.theta n - A P Q‖ ≤ 4*w ∧
    ‖(2*sqZ n) • (p.theta n - q.theta n) - B P Q‖ ≤ 4*w := by
  let xp := (p.plus n - (s + sqZ n) • p.theta n) - (q.plus n - (t + sqZ n) • q.theta n)
  let xm := (p.minus n - (s - sqZ n) • p.theta n) - (q.minus n - (t - sqZ n) • q.theta n)
  have hp' : ‖xp‖ ≤ w+w := norm_sub_le_of_le (hp.plus_err n hn) (hq.plus_err n hn)
  have hm' : ‖xm‖ ≤ w+w := norm_sub_le_of_le (hp.minus_err n hn) (hq.minus_err n hn)
  rw [← hP, ← hQ, A, B]
  constructor
  · calc
      _ = ‖-(xp+xm)‖ := by congr 1; dsimp [xp,xm]; module
      _ ≤ 4*w := by rw [norm_neg]; linarith [norm_add_le xp xm]
  · calc
      _ = ‖xm-xp‖ := by congr 1; dsimp [xp,xm]; module
      _ ≤ 4*w := by linarith [norm_sub_le xm xp]

/-- Pointwise elimination certificate; both signs stay close to the SAME `s • psi`. -/
structure Elimination (s t : ℤ) (A₀ E₀ : Phase) (p : Row) (n : ℕ) (D w : ℝ) : Prop where
  psi_err : ‖sqZ n • psi s t A₀ p n - E₀‖ ≤ 32*D*w
  plus_err : ‖Uplus s t A₀ E₀ p n - s • psi s t A₀ p n‖ ≤ 48*D*w
  minus_err : ‖Uminus s t A₀ E₀ p n - s • psi s t A₀ p n‖ ≤ 48*D*w
  plus_recip : ‖sqZ n • Uplus s t A₀ E₀ p n - s • E₀‖ ≤ 320*D^2*w
  minus_recip : ‖sqZ n • Uminus s t A₀ E₀ p n - s • E₀‖ ≤ 320*D^2*w

private theorem mul_norm_le {k : ℤ} {x : Phase} {b e : ℝ} (hk : ‖k‖ ≤ b) (hx : ‖x‖ ≤ e) :
    ‖k • x‖ ≤ b*e :=
  (norm_zsmul_le ..).trans (mul_le_mul hk hx (norm_nonneg _) ((norm_nonneg _).trans hk))

/-- If the three squares are at most `4D` (`D=M²` on the dyadic box), the
reciprocal errors are at most `320 D² w` on the pinned set. -/
theorem eliminate {Yp Ym : Host} {s t a : ℤ} {S : Finset ℕ} {D w : ℝ} {p q : Row}
    (hp : Aligned Yp Ym s a S w p) (hq : Aligned Yp Ym t a S w q) {n : ℕ} (hn : n ∈ S)
    {P Q : Phase} (hP : p.plus n - q.plus n = P) (hQ : p.minus n - q.minus n = Q)
    (hs : ‖s‖ ≤ 4*D) (ht : ‖t‖ ≤ 4*D) (hk : ‖sqZ n‖ ≤ 4*D) :
    Elimination s t (A P Q) (E t P Q) p n D w := by
  obtain ⟨hA,hB⟩ := pin_equations hp hq hn hP hQ
  let X := (2*s) • p.theta n - (2*t) • q.theta n - A P Q
  let Z := (2*sqZ n) • (p.theta n - q.theta n) - B P Q
  let ψ := psi s t (A P Q) p n
  let e := E t P Q
  let up := Uplus s t (A P Q) e p n
  let um := Uminus s t (A P Q) e p n
  have hL : ‖L s t‖ ≤ 16*D := by
    rw [L, Int.norm_eq_abs, Int.cast_mul, Int.cast_ofNat, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := norm_sub_le s t
    rw [Int.norm_eq_abs (s-t)] at h
    linarith
  have hψ : ‖sqZ n • ψ - e‖ ≤ 32*D*w := calc
    _ = ‖sqZ n • X - t • Z‖ := by congr 1; dsimp [ψ,psi,e,E,X,Z,L]; module
    _ ≤ _ := (norm_sub_le_of_le (mul_norm_le hk hA) (mul_norm_le ht hB)).trans_eq (by ring)
  have hup : ‖up - s • ψ‖ ≤ 48*D*w := calc
    _ = ‖L s t • (p.plus n - (s+sqZ n) • p.theta n) + (sqZ n • ψ - e)‖ := by
      congr 1; dsimp [up,Uplus,ψ,psi]; module
    _ ≤ _ := (norm_add_le_of_le (mul_norm_le hL (hp.plus_err n hn)) hψ).trans_eq (by ring)
  have hum : ‖um - s • ψ‖ ≤ 48*D*w := calc
    _ = ‖L s t • (p.minus n - (s-sqZ n) • p.theta n) - (sqZ n • ψ - e)‖ := by
      congr 1; dsimp [um,Uminus,ψ,psi]; module
    _ ≤ _ := (norm_sub_le_of_le (mul_norm_le hL (hp.minus_err n hn)) hψ).trans_eq (by ring)
  have hrec (u : Phase) (hu : ‖u - s • ψ‖ ≤ 48*D*w) : ‖sqZ n • u - s • e‖ ≤ 320*D^2*w := calc
    _ = ‖sqZ n • (u - s • ψ) + s • (sqZ n • ψ - e)‖ := by congr 1; module
    _ ≤ _ := (norm_add_le_of_le (mul_norm_le hk hu) (mul_norm_le hs hψ)).trans_eq (by ring)
  exact ⟨hψ,hup,hum,hrec _ hup,hrec _ hum⟩

/-- The fixed, scaled **image** of the zero-lag fiber, not an iterated sumset. -/
noncomputable def cubeList (Y : Host) (l : ℤ) : Finset Phase :=
  (vertFiber (W Y 4) 0).image (fun z => l • z)

theorem cubeList_card {Y : Host} {K : ℕ} (hY : SmallHost Y K) (hK : 0 < K) (l : ℤ) :
    (cubeList Y l).card ≤ K^10 := card_image_le.trans (hY.card_W hK 4 0)

/-- Exact cube containment for both signs. Offsets may coincide or be zero. -/
theorem cubes {Yp Ym : Host} {s a : ℤ} {S : Finset ℕ} {w : ℝ} {p : Row}
    (hp : Aligned Yp Ym s a S w p) (t : ℤ) (A₀ E₀ : Phase) {n i j k : ℕ}
    (hc : cubeCorners n i j k ⊆ S) :
    thirdDiff (Uplus s t A₀ E₀ p) n i j k ∈ cubeList Yp (L s t) ∧
    thirdDiff (Uminus s t A₀ E₀ p) n i j k ∈ cubeList Ym (L s t) := by
  constructor
  · apply thirdDiff_mem_scaled_vertFiber (a := a) (C := fun b => s + sqZ b) _
      (fun b hb => hp.plus_mem b (hc hb))
    simp only [thirdDiff,sqZ,Nat.cast_add]; ring
  · change thirdDiff (fun b => L s t • p.minus b - (s - sqZ b) • A₀ + E₀) n i j k ∈ _
    simp_rw [← sub_neg_eq_add _ E₀]
    apply thirdDiff_mem_scaled_vertFiber (a := a) (C := fun b => s - sqZ b) _
      (fun b hb => hp.minus_mem b (hc hb))
    simp only [thirdDiff,sqZ,Nat.cast_add]; ring

/-- The four `+` corners, including the triple shift, with signed integer directions. -/
def topZ (n i j k : ℤ) : Fin 4 → ℤ := ![n+i+j+k,n+i,n+j,n+k]

/-- The four `−` corners, including the base vertex. -/
def botZ (n i j k : ℤ) : Fin 4 → ℤ := ![n+i+j,n+i+k,n+j+k,n]

/-- Signed third difference. Membership in the image of `S` in `ℤ` below
ensures that all the `toNat`s recover the actual vertices, without truncation. -/
noncomputable def thirdZ (U : ℕ → Phase) (n i j k : ℤ) : Phase :=
  ∑ b, (U (topZ n i j k b).toNat - U (botZ n i j k b).toNat)

private theorem four_pairs {Y : Host} (a l : ℤ) (C : ℕ → ℤ) (y : ℕ → Phase)
    (x z : Fin 4 → ℕ) (A₀ E₀ : Phase)
    (hx : ∀ i, (C (x i)*a,y (x i)) ∈ Y) (hz : ∀ i, (C (z i)*a,y (z i)) ∈ Y)
    (hbal : ∑ i, (C (x i)-C (z i)) = 0) :
    (∑ i, ((l • y (x i) - C (x i) • A₀ - E₀) - (l • y (z i) - C (z i) • A₀ - E₀))) ∈
      cubeList Y l := by
  have hphase : (∑ i, ((l • y (x i) - C (x i) • A₀ - E₀) - (l • y (z i) - C (z i) • A₀ - E₀))) =
      l • (∑ i, (y (x i)-y (z i))) - (∑ i, (C (x i)-C (z i))) • A₀ := by
    rw [smul_sum,sum_smul,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; module
  rw [hphase,hbal,zero_smul,sub_zero]
  apply mem_image_of_mem
  have hlag : ∑ i, (C (x i)*a-C (z i)*a) = 0 := by simp_rw [← sub_mul]; rw [← sum_mul,hbal,zero_mul]
  simpa only [card_univ,Fintype.card_fin] using sum_pairSub_mem_vertFiber univ
    (fun i => (C (x i)*a, y (x i))) (fun i => (C (z i)*a, y (z i)))
    (fun i _ => hx i) (fun i _ => hz i) hlag

/-- All signed integer cubes contained in `S`, including negative, repeated,
and zero shifts. Four pairs are counted with multiplicity even if corners coincide. -/
theorem signed_cubes {Yp Ym : Host} {s a : ℤ} {S : Finset ℕ} {w : ℝ} {p : Row}
    (hp : Aligned Yp Ym s a S w p) (t : ℤ) (A₀ E₀ : Phase) {n i j k : ℤ}
    (hc : ∀ b, topZ n i j k b ∈ S.image (fun u : ℕ => (u:ℤ)) ∧
      botZ n i j k b ∈ S.image (fun u : ℕ => (u:ℤ))) :
    thirdZ (Uplus s t A₀ E₀ p) n i j k ∈ cubeList Yp (L s t) ∧
    thirdZ (Uminus s t A₀ E₀ p) n i j k ∈ cubeList Ym (L s t) := by
  have recover {v : ℤ} (hv : v ∈ S.image (fun u : ℕ => (u:ℤ))) : v.toNat ∈ S ∧ sqZ v.toNat = v^2 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv; simpa [sqZ] using hu
  let x := fun b => (topZ n i j k b).toNat
  let z := fun b => (botZ n i j k b).toNat
  have hb : ∑ b, (sqZ (x b)-sqZ (z b)) = 0 := by
    have ht b : sqZ (x b) = (topZ n i j k b)^2 := (recover (hc b).1).2
    have hu b : sqZ (z b) = (botZ n i j k b)^2 := (recover (hc b).2).2
    simp_rw [ht,hu]; simp [Fin.sum_univ_succ,topZ,botZ]; ring
  constructor
  · apply four_pairs a (L s t) (fun u => s + sqZ u) p.plus x z A₀ E₀
      (fun b => hp.plus_mem _ (recover (hc b).1).1) (fun b => hp.plus_mem _ (recover (hc b).2).1)
    simpa only [add_sub_add_left_eq_sub] using hb
  · unfold thirdZ Uminus; simp_rw [← sub_neg_eq_add _ E₀]
    apply four_pairs a (L s t) (fun u => s - sqZ u) p.minus x z A₀ (-E₀)
      (fun b => hp.minus_mem _ (recover (hc b).1).1) (fun b => hp.minus_mem _ (recover (hc b).2).1)
    calc
      _ = ∑ b, -(sqZ (x b)-sqZ (z b)) := sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [sum_neg_distrib,hb,neg_zero]

theorem norm_sq_le {n M : ℕ} (hn : n ≤ 2*M) : ‖sqZ n‖ ≤ 4*(M:ℝ)^2 := by
  simp only [sqZ, Int.norm_eq_abs, Int.cast_pow, Int.cast_natCast, abs_of_nonneg (sq_nonneg (n:ℝ))]
  have h : (n:ℝ) ≤ 2*M := by exact_mod_cast hn
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg n) h]

/-- In particular a separated, ordered dyadic pair gives a positive integer
scale between `M²/J` and `8M²`, before applying the reciprocal multiplier. -/
theorem L_bounds {m₁ m₂ M J : ℕ} (hm : M ≤ m₂) (hlt : m₂ < m₁) (hhi : m₁ ≤ 2*M)
    (hsep : M ≤ J*(m₁-m₂)) : 0 < L (sqZ m₁) (sqZ m₂) ∧
      (M:ℤ)^2 ≤ J*L (sqZ m₁) (sqZ m₂) ∧ L (sqZ m₁) (sqZ m₂) ≤ 8*(M:ℤ)^2 := by
  let x := (m₁:ℤ) - m₂
  have hx : 0 < x := by dsimp [x]; omega
  have hm' : (M:ℤ) ≤ (m₁:ℤ) + m₂ := by omega
  have hj : (M:ℤ) ≤ J*x := by
    have hj' : (M:ℤ) ≤ (J:ℤ)*((m₁-m₂:ℕ):ℤ) := by exact_mod_cast hsep
    simpa only [Nat.cast_sub hlt.le, x] using hj'
  have he : L (sqZ m₁) (sqZ m₂) = 2*x*((m₁:ℤ)+m₂) := by dsimp [L,sqZ,x]; ring
  constructor
  · rw [he]; have : 0 < (m₁:ℤ)+m₂ := by omega
    positivity
  constructor
  · rw [he]; nlinarith [mul_le_mul hj hm' (Int.natCast_nonneg M) (by positivity : 0 ≤ (J:ℤ)*x),
      (show 0 ≤ (J:ℤ)*x*((m₁:ℤ)+m₂) by positivity)]
  · dsimp [L,sqZ]
    have hu : (m₁:ℤ) ≤ 2*(M:ℤ) := by exact_mod_cast hhi
    nlinarith [mul_self_le_mul_self (Int.natCast_nonneg m₁) hu, sq_nonneg (m₂:ℤ)]

/-- Local quantitative interface to the two-scale reciprocal lemma. Its scale
room and small-ε condition belong in a theorem *establishing* `ReciprocalAt`.
`K` controls input density and cube list size; `J` controls all output losses. -/
def ReciprocalAt (M K J : ℕ) (ε : ℝ) : Prop :=
  ∀ (S : Finset ℕ), S ⊆ Icc M (2*M) → M ≤ K*S.card →
    ∀ (U : ℕ → Phase) (C : Phase) (V : Finset Phase), V.card ≤ K →
      (∀ n ∈ S, ‖sqZ n • U n - C‖ ≤ ε) →
      (∀ n i j k, cubeCorners n i j k ⊆ S → thirdDiff U n i j k ∈ V) →
      ∃ (d : ℕ) (T : Finset ℕ), 0 < d ∧ d ≤ J ∧ T ⊆ S ∧ M ≤ J*T.card ∧
        ∀ n ∈ T, ‖d • U n‖ ≤ J*ε/(M:ℝ)^2

/-- Near-vanishing of just the plus sign forces near-vanishing on the *same*
index at the minus sign. No second invocation of the reciprocal theorem. -/
theorem Elimination.both_small {s t : ℤ} {A₀ E₀ : Phase} {p : Row} {n M d J : ℕ} {w : ℝ}
    (h : Elimination s t A₀ E₀ p n ((M:ℝ)^2) w) (hM : 0 < M) (hd : d ≤ J) (hw : 0 ≤ w)
    (hu : ‖d • Uplus s t A₀ E₀ p n‖ ≤ J*(320*(M:ℝ)^4*w)/(M:ℝ)^2) :
    ‖d • Uplus s t A₀ E₀ p n‖ ≤ 416*J*(M:ℝ)^2*w ∧
    ‖d • Uminus s t A₀ E₀ p n‖ ≤ 416*J*(M:ℝ)^2*w := by
  let up := Uplus s t A₀ E₀ p n
  let um := Uminus s t A₀ E₀ p n
  let b := s • psi s t A₀ p n
  have hu' : ‖d • up‖ ≤ 320*J*(M:ℝ)^2*w := hu.trans_eq (by field_simp)
  have diff : ‖um-up‖ ≤ 96*(M:ℝ)^2*w := calc
    _ = ‖(um-b)-(up-b)‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le_of_le h.minus_err h.plus_err).trans_eq (by ring)
  have hmul : ‖d • (um-up)‖ ≤ J*(96*(M:ℝ)^2*w) := norm_nsmul_le.trans
    (mul_le_mul (by exact_mod_cast hd) diff (norm_nonneg _) (Nat.cast_nonneg J))
  constructor
  · exact hu'.trans (by nlinarith only [show 0 ≤ (J:ℝ)*(M:ℝ)^2*w by positivity])
  · calc
      _ = ‖d • (um-up) + d • up‖ := by rw [nsmul_sub,sub_add_cancel]
      _ ≤ _ := (norm_add_le_of_le hmul hu').trans_eq (by ring)

/-- A simultaneous ray hit in the two *original* difference hosts at one exact lag. -/
def RayHit (Yp Ym : Host) (l a : ℤ) (φ : Phase) (r : ℤ) (e : ℝ) : Prop :=
  ∃ zp zm : Phase, (r*a,zp) ∈ W Yp 1 ∧ (r*a,zm) ∈ W Ym 1 ∧
    ‖l • zp - r • φ‖ ≤ e ∧ ‖l • zm - r • φ‖ ≤ e

/-- The plus witnesses are subtracted forwards, the minus witnesses backwards.
This holds for *every ordered pair*, also `n=n'` and negative multipliers. -/
theorem ray_of_pair {Yp Ym : Host} {s t a : ℤ} {S : Finset ℕ} {w e : ℝ} {p : Row}
    (hp : Aligned Yp Ym s a S w p) (d : ℕ) (A₀ E₀ : Phase) {n m : ℕ}
    (hn : n ∈ S) (hm : m ∈ S)
    (hnp : ‖d • Uplus s t A₀ E₀ p n‖ ≤ e) (hnm : ‖d • Uminus s t A₀ E₀ p n‖ ≤ e)
    (hmp : ‖d • Uplus s t A₀ E₀ p m‖ ≤ e) (hmm : ‖d • Uminus s t A₀ E₀ p m‖ ≤ e) :
    RayHit Yp Ym (d * L s t) a (d • A₀) (sqZ n - sqZ m) (2*e) := by
  refine ⟨p.plus n-p.plus m, p.minus m-p.minus n, ?_, ?_, ?_, ?_⟩
  · exact mem_vertFiber.mp (sub_mem_fiber (hp.plus_mem n hn) (hp.plus_mem m hm) (by ring))
  · exact mem_vertFiber.mp (sub_mem_fiber (hp.minus_mem m hm) (hp.minus_mem n hn) (by ring))
  · calc
      _ = ‖d • Uplus s t A₀ E₀ p n - d • Uplus s t A₀ E₀ p m‖ := by congr 1; unfold Uplus; module
      _ ≤ _ := (norm_sub_le_of_le hnp hmp).trans_eq (by ring)
  · calc
      _ = ‖d • Uminus s t A₀ E₀ p m - d • Uminus s t A₀ E₀ p n‖ := by congr 1; unfold Uminus; module
      _ ≤ _ := (norm_sub_le_of_le hmm hnm).trans_eq (by ring)

/-- For one base: pay at most `K^8` to pin the two differences; the fixed plus
cube list costs at most `K^10`. The quantitative reciprocal implication at
that enlarged input budget yields `M ≤ J*#T` and radius `832 J M² w`. -/
theorem one_base {M K J m₁ m₂ : ℕ} {Yp Ym : Host} {a : ℤ} {S : Finset ℕ} {w : ℝ} {p q : Row}
    (hM : 0 < M) (hK : 0 < K) (hm₁ : m₁ ≤ 2*M) (hm₂ : m₂ ≤ 2*M)
    (hYp : SmallHost Yp K) (hYm : SmallHost Ym K) (hbox : S ⊆ Icc M (2*M)) (hd : M ≤ K*S.card)
    (hp : Aligned Yp Ym (sqZ m₁) a S w p) (hq : Aligned Yp Ym (sqZ m₂) a S w q)
    (recip : ReciprocalAt M (K^10) J (320*(M:ℝ)^4*w)) :
    ∃ (d : ℕ) (T : Finset ℕ) (P Q : Phase), 0 < d ∧ d ≤ J ∧ T ⊆ S ∧ M ≤ J*T.card ∧
      Pinned p q P Q T ∧ ∀ r ∈ squareDiffs T,
        RayHit Yp Ym (d * L (sqZ m₁) (sqZ m₂)) a (d • A P Q) r (832*J*(M:ℝ)^2*w) := by
  classical
  let s := sqZ m₁
  let t := sqZ m₂
  have hne : S.Nonempty := by
    by_contra! hn; simp [hn] at hd; omega
  have hw : 0 ≤ w := by obtain ⟨n,hn⟩ := hne; exact (norm_nonneg _).trans (hp.plus_err n hn)
  obtain ⟨P,_,Q,_,I,hIS,hI,hi⟩ := pin_differences hp hq hne
  have hden : M ≤ K^10*I.card := calc
    M ≤ K*S.card := hd
    _ ≤ K*((K^4*K^4)*I.card) := Nat.mul_le_mul_left _ (hI.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (hYp.card_W hK 1 _) (hYm.card_W hK 1 _))))
    _ = K^9*I.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (by decide))
  let a₀ := A P Q
  let e := E t P Q
  have he (n : ℕ) (hn : n ∈ I) : Elimination s t a₀ e p n ((M:ℝ)^2) w :=
    eliminate hp hq (hIS hn) (hi n hn).1 (hi n hn).2 (norm_sq_le hm₁) (norm_sq_le hm₂)
      (norm_sq_le (mem_Icc.mp (hbox (hIS hn))).2)
  obtain ⟨d,T,hd₀,hdJ,hTI,hcount,hsmall⟩ := recip I (hIS.trans hbox) hden
    (Uplus s t a₀ e p) (s • e) (cubeList Yp (L s t)) (cubeList_card hYp hK _)
    (fun n hn => (he n hn).plus_recip.trans_eq (by ring))
    (fun _ _ _ _ hc => (cubes hp t a₀ e (hc.trans hIS)).1)
  have hu (n : ℕ) (hn : n ∈ T) := (he n (hTI hn)).both_small hM hdJ hw (hsmall n hn)
  refine ⟨d,T,P,Q,hd₀,hdJ,hTI.trans hIS,hcount,fun n hn => hi n (hTI hn),?_⟩
  intro r hr
  obtain ⟨n,hn,m,hm,rfl⟩ := mem_squareDiffs.mp hr
  convert ray_of_pair (t := t) hp d a₀ e (hIS (hTI hn)) (hIS (hTI hm))
    (hu n hn).1 (hu n hn).2 (hu m hm).1 (hu m hm).2 using 1; ring

/-- Fixed rows, arbitrarily many bases. Freeze one reciprocal multiplier `d`
over the bases. The base phases can still depend on `a`. The same entire set
`squareDiffs (T a)` and the same phase `φ a` work for both independent hosts. -/
theorem fixed_rows {M K J m₁ m₂ : ℕ} {Yp Ym : Host} (bases : Finset ℤ)
    (S : ℤ → Finset ℕ) (p q : ℤ → Row) {w : ℝ} (hM : 0 < M) (hK : 0 < K) (hJ : 0 < J)
    (hm₁ : m₁ ≤ 2*M) (hm₂ : m₂ ≤ 2*M) (hYp : SmallHost Yp K) (hYm : SmallHost Ym K)
    (hbox : ∀ a ∈ bases, S a ⊆ Icc M (2*M)) (hd : ∀ a ∈ bases, M ≤ K*(S a).card)
    (hp : ∀ a ∈ bases, Aligned Yp Ym (sqZ m₁) a (S a) w (p a))
    (hq : ∀ a ∈ bases, Aligned Yp Ym (sqZ m₂) a (S a) w (q a))
    (recip : ReciprocalAt M (K^10) J (320*(M:ℝ)^4*w)) :
    ∃ (d : ℕ) (G : Finset ℤ) (φ : ℤ → Phase) (T : ℤ → Finset ℕ),
      0 < d ∧ d ≤ J ∧ G ⊆ bases ∧ bases.card ≤ J*G.card ∧ ∀ a ∈ G,
        T a ⊆ S a ∧ M ≤ J*(T a).card ∧
        (M:ℝ)^2 ≤ 256*(J:ℝ)^4*(1+Real.log (4*(M:ℝ)))^2*(squareDiffs (T a)).card ∧
        ∀ r ∈ squareDiffs (T a), |r| ≤ 4*(M:ℤ)^2 ∧
          RayHit Yp Ym (d * L (sqZ m₁) (sqZ m₂)) a (φ a) r (832*J*(M:ℝ)^2*w) := by
  classical
  choose! d T P Q hpos hcap hTS hsize _ hhit using fun a (ha : a ∈ bases) =>
    one_base hM hK hm₁ hm₂ hYp hYm (hbox a ha) (hd a ha) (hp a ha) (hq a ha) recip
  obtain ⟨j,G,hj,hjJ,hG,hcnt,hfix⟩ := RadixSlope773.freeze hJ d
    (fun a ha => ⟨hpos a ha,hcap a ha⟩)
  refine ⟨j,G,fun a => j • A (P a) (Q a),T,hj,hjJ,hG,hcnt,?_⟩
  intro a ha
  have hb := hG ha
  have hTbox := (hTS a hb).trans (hbox a hb)
  refine ⟨hTS a hb,hsize a hb,rich_squareDiffs hM hTbox (hsize a hb),fun r hr =>
    ⟨abs_of_mem_squareDiffs hTbox hr,?_⟩⟩
  simpa only [hfix a ha] using hhit a hb r hr

/-- Real-lift interface to §1: scale only the phases of each host. The `Near`
radius is unchanged, and the same base lift `phaseLift φ` works for both signs. -/
theorem RayHit.scaled_lifts {Yp Ym : Host} {l a r : ℤ} {φ : Phase} {e : ℝ}
    (h : RayHit Yp Ym l a φ r e) :
    (∃ y : ℝ, (r*a,(y:Phase)) ∈ W (phaseImage (l • AddMonoidHom.id Phase) Yp) 1 ∧
      RadixSlope773.Near (y-r*phaseLift φ) e) ∧
    (∃ y : ℝ, (r*a,(y:Phase)) ∈ W (phaseImage (l • AddMonoidHom.id Phase) Ym) 1 ∧
      RadixSlope773.Near (y-r*phaseLift φ) e) := by
  obtain ⟨zp,zm,hp,hm,ep,em⟩ := h
  have lift {Y : Host} {z : Phase} (hz : (r*a,z) ∈ W Y 1) (he : ‖l • z-r • φ‖ ≤ e) :
      ∃ y : ℝ, (r*a,(y:Phase)) ∈ W (phaseImage (l • AddMonoidHom.id Phase) Y) 1 ∧
        RadixSlope773.Near (y-r*phaseLift φ) e := by
    refine ⟨phaseLift (l • z), ?_, ?_⟩
    · rw [coe_phaseLift, ← phaseImage_W]
      exact mem_phaseImage.mpr ⟨z,hz,rfl⟩
    · rwa [near_iff_norm_coe,AddCircle.coe_sub,coe_int_mul,coe_phaseLift,coe_phaseLift]
  exact ⟨lift hp ep,lift hm em⟩

/-- Once the §1 common-slope estimate holds on a base, it propagates to *both*
original, unscaled witnesses with the same modulus and slope. -/
theorem RayHit.packet {Yp Ym : Host} {l a r : ℤ} {φ v : Phase} {e η : ℝ} {S : ℕ}
    (h : RayHit Yp Ym l a φ r e) (hbase : ‖S • φ - a • v‖ ≤ η) :
    ∃ zp zm : Phase, (r*a,zp,zm) ∈ jointSupport (W Yp 1) (W Ym 1) ∧
      ‖((S:ℤ)*l) • zp - (r*a) • v‖ ≤ S*e + ‖r‖*η ∧
      ‖((S:ℤ)*l) • zm - (r*a) • v‖ ≤ S*e + ‖r‖*η := by
  obtain ⟨zp,zm,hp,hm,ep,em⟩ := h
  have est (z : Phase) (hz : ‖l • z - r • φ‖ ≤ e) :
      ‖((S:ℤ)*l) • z - (r*a) • v‖ ≤ S*e + ‖r‖*η := calc
    _ = ‖S • (l • z - r • φ) + r • (S • φ - a • v)‖ := by congr 1; module
    _ ≤ _ := norm_add_le_of_le (norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg S)))
      (mul_norm_le le_rfl hbase)
  exact ⟨zp,zm,mem_jointSupport.mpr ⟨hp,hm⟩,est zp ep,est zm em⟩

end Erdos773.RowRays
