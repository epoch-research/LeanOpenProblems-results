import Submission.E773.ZoomScales2
import Submission.E773.RayWindow2
import Submission.E773.FinalCloud

/-! # Iterating a prescribed-stride ray enlargement up to the physical horizon

The length of the iteration is an absolute constant.  The old cloud is in a
sum-difference layer of *bounded rank*, not in a vertically dilated piece.
The cost of querying the old cloud's interval list is included at every step.
-/

namespace E773.Zoom2
noncomputable section
open scoped Pointwise

/-- One local enlargement in its finite, same-budget form. All the observations
live on the actual two physical sets, the result on their sumset. -/
def EnlargeLaw : Prop := ∀ {P M R K g J n m q : ℕ} {X Y : Finset Plane} {α b₀ θ b : T},
  2 ≤ K → 0 < g → g ≤ R → 1 ≤ n → 1 ≤ m → m ≤ K → 1 ≤ q → q ≤ K →
  4*K^4 ≤ J → J ≤ M → g*J ≤ R → R ≤ 2*g*J → 24*K^10 ≤ P →
  n*R ≤ K*g*M → g*M ≤ K*(n*R) →
  cloud P R K m α b₀ X →
  (∃ C ⊆ Finset.Icc (1:ℤ) ((K*M:ℕ):ℤ), M ≤ K*C.card ∧ ∃ x : ℤ → T, ∀ e ∈ C,
     ((g:ℤ)*e,x e) ∈ Y ∧ ‖(q:ℤ)•x e - e•θ - b‖ ≤ (K:ℝ)/P) →
  (∀ s:ℤ, ∃ centers : Finset T, centers.card ≤ K ∧ ∀ z ∈ Y,
     z.1 ∈ Finset.Icc s (s+(R:ℤ)) → ∃ b' ∈ centers,
       ‖(m:ℤ)•z.2 - z.1•α - b'‖ ≤ (K:ℝ)/P) →
  ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ K^20 ∧ ∃ α' b' : T, cloud P (n*R) (K^20) m' α' b' (X+Y)

/-- Budget monotonicity of the original, normalized cloud predicate. -/
theorem weaken_cloud {P L K B q : ℕ} {α b : T} {A : Finset Plane}
    (h : cloud P L K q α b A) (hKB : K ≤ B) : cloud P L B q α b A := by
  obtain ⟨S,hS,hd,hfit⟩ := h
  refine ⟨S,hS,hd.trans (Nat.mul_le_mul_right _ hKB),fun x hx => ?_⟩
  obtain ⟨ht,hr⟩ := hfit x hx
  exact ⟨ht.trans (by exact_mod_cast Nat.mul_le_mul_right L hKB),
    hr.trans (div_le_div_of_nonneg_right (by exact_mod_cast hKB) (Nat.cast_nonneg P))⟩

private lemma pow_ge {A n : ℕ} (hA : 1≤A) (hn : 1≤n) : A ≤ A ^ n := by
  simpa using pow_le_pow_right₀ hA hn

/-- A polynomial cost large enough even for the list queries on the final layers. -/
def growth (j : ℕ) : ℕ := 400100 * 100^j

theorem growth_zero : growth 0 = 400100 := by simp [growth]
theorem growth_succ (j : ℕ) : growth (j+1) = growth j * 100 := by
  simp only [growth, pow_succ, Nat.mul_assoc]
theorem growth_mono : Monotone growth := by
  intro i j hij
  exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide : 1≤100) hij)
theorem growth_min (j : ℕ) : 400100 ≤ growth j := growth_mono (Nat.zero_le j)

/-- Polynomial list budget; `extra` permits its use for a layer and for the final
return to the actual piece without a second induction. -/
private lemma list_cost {p B d t extra : ℕ} (hp : p ≤ B) (hB : 2 ≤ B)
    (ht : t ≤ d) (hd : 1 ≤ d) (he : extra ≤ 3) :
    p^t * B^d * (2*B^d+extra) ≤ (B^d)^5 := by
  let C := B^d
  have hC : 2 ≤ C := hB.trans (pow_ge (by omega) hd)
  have hpow : p^t ≤ C := (Nat.pow_le_pow_left hp t).trans (pow_le_pow_right₀ (by omega) ht)
  have hc : 2*C+extra ≤ C^3 := by
    have hsub : 2*C+extra ≤ 4*C := by omega
    have h4 : 4 ≤ C^2 := by simpa using Nat.pow_le_pow_left hC 2
    exact hsub.trans (by simpa only [pow_succ] using Nat.mul_le_mul_right C h4)
  change p^t * C * (2*C+extra) ≤ C^5
  calc
    _ ≤ C*C*C^3 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hpow) hc
    _ = C^5 := by ring

/-- Convert a ray at the old budget to actual witnesses for `EnlargeLaw`. -/
private lemma enlarge_fit {P M B K g : ℕ} {Y : Finset Plane} (hBK : B ≤ K) (hK : 1 ≤ K)
    (hr : Ray P M B g Y) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ θ b : T, ∃ C ⊆ Finset.Icc (1:ℤ) ((K*M:ℕ):ℤ),
    M ≤ K*C.card ∧ ∃ x : ℤ → T, ∀ e ∈ C, ((g:ℤ)*e,x e) ∈ Y ∧
      ‖(q:ℤ)•x e - e•θ - b‖ ≤ (K:ℝ)/P := by
  classical
  obtain ⟨q,hq,hqB,θ,b,E,hE,hM,hfit⟩ := hr
  choose! x hx herr using hfit
  refine ⟨q,hq,hqB.trans hBK,θ,b,E,fun e he => ?_, hM.trans (Nat.mul_le_mul_right _ hBK),
    x,fun e he => ⟨hx e he,(herr e he).trans ?_⟩⟩
  · have he' := Finset.mem_Icc.mp (hE he)
    exact Finset.mem_Icc.mpr ⟨he'.1,he'.2.trans (by exact_mod_cast Nat.le_mul_of_pos_left M hK)⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hBK) (Nat.cast_nonneg P)

/-- Supply actual `EnlargeLaw` lists on the new two-term layer of a piece. -/
private lemma enlarge_list {N p L B P m j K : ℕ} {Z : Piece N p} {α b : T}
    (hN : 0<N) (hL : 0<L) (hc : cloud P L B m α b (Z.layer j j))
    (hsize : p^((j+2)+(j+2)+3)*B*(2*B+2) ≤ K) (hw : 2*B ≤ K) :
    ∀ s:ℤ, ∃ C : Finset T, C.card ≤ K ∧ ∀ z ∈ Z.layer 2 2, z.1 ∈ Finset.Icc s (s+(L:ℤ)) →
      ∃ c ∈ C, ‖(m:ℤ)•z.2 - z.1•α - c‖ ≤ (K:ℝ)/P := by
  classical
  intro s
  let Y := (Z.layer 2 2).filter fun z => z.1 ∈ Finset.Icc s (s+(L:ℤ))
  obtain ⟨C,-,hs,hcover⟩ := Z.listCover_cloud (D := 1) hN hL hc (Finset.filter_subset _ _) (a:=s)
    (fun z (hz : z∈Y) => by simpa only [one_mul] using Finset.mem_Icc.mp (Finset.mem_filter.mp hz).2)
  refine ⟨C.image (residual (m:ℤ) α), Finset.card_image_le.trans (hs.trans hsize), fun z hz ht => ?_⟩
  obtain ⟨w,hwC,hres⟩ := hcover z (Finset.mem_filter.mpr ⟨hz,ht⟩)
  refine ⟨residual (m:ℤ) α w,Finset.mem_image_of_mem _ hwC,hres.trans ?_⟩
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hw) (Nat.cast_nonneg P)

/-- The guaranteed separation between geometric and budget scales, independent
of all input sets. Its value need never be evaluated. -/
def zoomExponent := growth 99999

private theorem scale_step (enlarge : EnlargeLaw) {P l p B j : ℕ} (Z : Piece (bigN l) p)
    (hj : j < 99998) (hB : 2 ≤ B) (hp : p ≤ B) (hroom : B^(growth (j+1)) ≤ l)
    (hNP : bigN l ≤ P) (hrays : PrescribedRays P l B (Z.layer 2 2))
    {m : ℕ} {α b₀ : T} (hm : 1 ≤ m) (hmB : m ≤ B^(growth j))
    (hold : cloud P (l^(j+2)) (B^(growth j)) m α b₀ (Z.layer (2*j+2) (2*j+2))) :
    ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ B^(growth (j+1)) ∧ ∃ α' b' : T,
    cloud P (l^((j+1)+2)) (B^(growth (j+1))) m' α' b' (Z.layer (2*(j+1)+2) (2*(j+1)+2)) := by
  let d := growth j
  let C := B^d
  let K := C^5
  let W := l^(j+1)
  let L := l^(j+2)
  let M := short l
  have hB₁ : 1 ≤ B := by omega
  have hd : 400100 ≤ d := growth_min j
  have hC₂ : 2 ≤ C := hB.trans (pow_ge hB₁ (by omega))
  have hK₂ : 2 ≤ K := hC₂.trans (pow_ge (by omega) (by decide : 1≤5))
  have hBK : B^4 ≤ K := (pow_le_pow_right₀ hB₁ (by omega : 4≤d)).trans
    (pow_ge (by omega : 1≤C) (by decide : 1≤5))
  have hCK : C ≤ K := pow_ge (by omega) (by decide)
  have hBKl : B ≤ K := (pow_ge hB₁ (by decide : 1≤4)).trans hBK
  have hK20 : K^20 = B^(growth (j+1)) := by
    rw [growth_succ]; simp only [K,C,←pow_mul]; congr 1; omega
  have hKl : K^20 ≤ l := hK20.symm ▸ hroom
  have hKl' : K ≤ l := (pow_ge (by omega) (by decide : 1≤20)).trans hKl
  have hl : 1 ≤ l := by omega
  have hN : 0 < bigN l := pow_pos hl _
  have hL : 0 < L := pow_pos hl _
  have hN' : l ≤ bigN l := pow_ge hl (by decide : 1≤100000)
  obtain ⟨u,hu,hlo,hhi,hr⟩ := select_of_prescribed hB (hBK.trans hKl') hrays hj
  have h4K : 4 ≤ K^2 := by simpa using Nat.pow_le_pow_left hK₂ 2
  have hG : (4*K^4)*B^4 ≤ l := calc
    _ ≤ K^2*K^4*K := Nat.mul_le_mul (Nat.mul_le_mul_right _ h4K) hBK
    _ = K^7 := by ring
    _ ≤ l := (pow_le_pow_right₀ (by omega) (by decide : 7≤20)).trans hKl
  obtain ⟨hJ,hJM⟩ := power_window_bounds hu hlo hhi (hBK.trans hKl') hG
  have hJpos : 0<L/u := (show 0 < 4*K^4 by positivity).trans_le hJ
  obtain ⟨hsmall, hspan⟩ := floor_span hu hJpos
  have huL : u ≤ L := (Nat.le_mul_of_pos_right u hJpos).trans hsmall
  have h24 : 24 ≤ K^5 := by exact (by decide : 24 ≤ 2^5).trans (Nat.pow_le_pow_left hK₂ 5)
  have hP : 24*K^10 ≤ P := calc
    _ ≤ K^5*K^10 := Nat.mul_le_mul_right _ h24
    _ = K^15 := by ring
    _ ≤ l := (pow_le_pow_right₀ (by omega) (by decide : 15≤20)).trans hKl
    _ ≤ P := hN'.trans hNP
  have heq : l*L = W*M := by simp only [L,W,M,short,pow_succ,pow_zero]; ring
  have hvol₁ : l*L ≤ K*u*M := heq ▸ Nat.mul_le_mul_right M (hlo.trans (Nat.mul_le_mul_right _ hBK))
  have hvol₂ : u*M ≤ K*(l*L) := by
    rw [heq,←Nat.mul_assoc]; exact Nat.mul_le_mul_right M (hhi.trans (Nat.mul_le_mul_right _ hBK))
  obtain ⟨q,hq,hqK,θ,b,hray⟩ := enlarge_fit hBKl (by omega : 1≤K) hr
  have hsize : p^(((2*j+2)+2)+((2*j+2)+2)+3)*C*(2*C+2) ≤ K :=
    list_cost hp hB (by omega) (by omega) (by decide)
  have hw : 2*C ≤ K := calc
    _ ≤ C*C := Nat.mul_le_mul_right _ hC₂
    _ = C^2 := by ring
    _ ≤ K := pow_le_pow_right₀ (by omega) (by decide : 2≤5)
  obtain ⟨m',hm',hm'K,α',b',hnext⟩ := enlarge hK₂ hu huL hl hm
    (hmB.trans hCK) hq hqK hJ hJM hsmall ((le_of_lt hspan).trans_eq (Nat.mul_assoc ..).symm)
    hP hvol₁ hvol₂ (weaken_cloud hold hCK) hray (enlarge_list hN hL hold hsize hw)
  refine ⟨m',hm',hm'K.trans_eq hK20,α',b',?_⟩
  have hlen : l*L = l^((j+1)+2) := ((pow_succ l (j+2)).trans (mul_comm ..)).symm
  simpa only [hK20,Z.layer_add,show 2*j+2+2 = 2*(j+1)+2 by omega,hlen] using hnext

set_option exponentiation.threshold 400010 in
/-- End-to-end geometric assembly: prescribed sharp rays imply an actual affine
cloud on the ORIGINAL points at the physical length, using only the indicated
one-scale enlargement theorem. The input `K` of the piece need not equal the
prescribed-ray budget `B`. -/
theorem full_cloud_of_enlarge (enlarge : EnlargeLaw) {P l p B : ℕ} (Z : Piece (bigN l) p)
    (hp : 2 ≤ p) (hpB : p ≤ B) (hroom : B^zoomExponent ≤ l) (hNP : bigN l ≤ P)
    (hrays : PrescribedRays P l B (Z.layer 2 2)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ B^zoomExponent ∧ ∃ α b : T,
      cloud P (bigN l) (B^zoomExponent) m α b Z.pts := by
  have hB : 2≤B := hp.trans hpB
  have hB₁ : 1≤B := by omega
  have hclose (j : ℕ) (hj : j ≤ 99999) : B^(growth j) ≤ l :=
    (pow_le_pow_right₀ hB₁ (growth_mono hj)).trans hroom
  have h4 : B^4 ≤ B^(growth 0) := pow_le_pow_right₀ hB₁ (by rw [growth_zero]; decide)
  obtain ⟨m,hm,hm0,α,b,hstart⟩ := seed_of_prescribed hB (h4.trans (hclose 0 (by decide))) hrays
  have init := weaken_cloud hstart h4
  have allscales (j : ℕ) (hj : j ≤ 99998) :
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ B^(growth j) ∧ ∃ α b : T,
        cloud P (l^(j+2)) (B^(growth j)) m α b (Z.layer (2*j+2) (2*j+2)) := by
    induction j with
    | zero => exact ⟨m,hm,hm0.trans h4,α,b,init⟩
    | succ j ih =>
      obtain ⟨m',hm',hmB,α',b',hc⟩ := ih (by omega)
      exact scale_step enlarge Z (by omega) hB hpB (hclose _ (by omega)) hNP hrays hm' hmB hc
  obtain ⟨q,hq,hqB,θ,b₀,hfull⟩ := allscales 99998 (by decide)
  let t := 99998
  let C := B^(growth t)
  have hExp : C^100 = B^zoomExponent := by rw [show zoomExponent = growth (t+1) from rfl,growth_succ,pow_mul]
  have hC : 2 ≤ C := hB.trans (pow_ge hB₁ ((by decide : 1≤400100).trans (growth_min t)))
  have hCB : C ≤ B^zoomExponent := (pow_ge (by omega) (by decide : 1≤100)).trans_eq hExp
  have hl : 1 ≤ l := by exact (show 1 ≤ B^zoomExponent from one_le_pow₀ hB₁).trans hroom
  have hN : 0 < bigN l := pow_pos hl _
  obtain ⟨b',hactual⟩ := Z.cloud_pts_of_layer_cloud (N:=bigN l) hN hp ((by decide : 1≤2).trans hC) hfull
  have hsize : p^((2*t+2)+(2*t+2)+5)*C*(2*C+3) ≤ C^5 := list_cost hpB hB
    ((by decide : (2*99998+2)+(2*99998+2)+5 ≤ 400100).trans (growth_min t))
    ((by decide : 1≤400100).trans (growth_min t)) le_rfl
  exact ⟨q,hq,hqB.trans hCB,θ,b', weaken_cloud hactual
    (hsize.trans ((pow_le_pow_right₀ ((by decide : 1≤2).trans hC) (by decide : 5≤100)).trans_eq hExp))⟩

end
end E773.Zoom2
