import Submission.P773Records
import Submission.P773Comb

/-!
# From a polar family to strips on both original graphs

The finite curvature menu is constructed on the actual interval chart. After
reciprocal-comb elimination we undo the polar multiplier and take positive
square differences. A divisor count gives the density of that (unweighted)
index set, and the corresponding trace lives in a signed sum of the original
graph with a small translate menu. The two applications of gluing have the
same exponent but need not have the same strip parameters.
-/

namespace P773FamilyStrip

open Finset P773Records
open scoped Pointwise

noncomputable section

/-- A single strip containing many *distinct horizontal coordinates*. -/
def ManyStrip (X : Finset Point) (N K C : ℕ) : Prop :=
  ∃ σ lam : ℝ, N ≤ K^C*(P773Glue.horizontals (P773Glue.strip X σ lam ((K:ℝ)^C/N))).card

private def pt (F : ℤ → ℝ) (s k : ℕ) : Point :=
  ((s:ℤ)*(k:ℤ)^2, squareRole F s k)

private theorem pt_mem {X U : Finset Point} {F : ℤ → ℝ} {s k T M : ℕ}
    (hchart : Chart X U F (T*M^2)) (hs : s ≤ T) (hk : k ≤ M) :
    pt F s k ∈ U+(X-X) := by
  apply hchart.onInterval _ (by positivity)
  exact_mod_cast Nat.mul_le_mul hs (Nat.pow_le_pow_left hk 2)

/-- At each exact index curvature `t`, all vertical curvatures are images of
points in a *single* fiber, at `s*t`. The bound comes from original doubling,
not from any hypothesis about the fibers of the chart. -/
theorem square_menu {X U : Finset Point} {F : ℤ → ℝ} {J : Finset ℕ} {M N H T s : ℕ}
    (hN : 0<N) (hx : GraphOK X N H) (hU : U.card ≤ H) (hc : Chart X U F (T*M^2))
    (hs : s ≤ T) (hJ : J ⊆ Icc 1 M) (D α β : ℝ) :
    P773Comb.FiberMenu (H^15) J (fun k => D*squareRole F s k-α*(k:ℝ)^2-β) := by
  let G := U+(X-X)
  have hiter := P773Glue.mixed_iterate_card (a:=1) (b:=1) (U:=U) (G:=G)
    (hx.nonempty hN) (by simp [G]) hU hx.2.2.2 hx.2.2.1 2
  have hp {k : ℕ} (hk : k ∈ J) : pt F s k ∈ G := pt_mem hc hs (mem_Icc.mp (hJ hk)).2
  intro t
  let V := P773Glue.fiber (2 • (G-G)) ((s:ℤ)*t)
  have hV : V.card ≤ H^15 := P773Glue.fiber_bound hN hx.2.1 hiter _
  refine ⟨V.image (fun p => D*p.2-α*t),card_image_le.trans hV,?_⟩
  intro a ha b hb c hcc d hd he
  refine mem_image.mpr ⟨(pt F s a-pt F s b)+(pt F s d-pt F s c),mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · rw [two_nsmul]; exact add_mem_add (sub_mem_sub (hp ha) (hp hb)) (sub_mem_sub (hp hd) (hp hcc))
  · simp only [Prod.fst_add,Prod.fst_sub,pt,←he]; ring
  · have her : (a:ℝ)^2-b^2-c^2+d^2=(t:ℝ) := by exact_mod_cast he
    simp only [Prod.snd_add,Prod.snd_sub,pt,←her]; ring

/-- One role of a slice fit, after putting all prefactors at the comb scale. -/
private def Fitted (f : ℕ → ℝ) (M N B : ℕ) : Prop :=
  ∃ J ⊆ Icc 1 M, M ≤ B*J.card ∧ (∀ k ∈ J, M ≤ B*k) ∧
    ∃ D : ℤ, 1 ≤ D ∧ D ≤ (B:ℤ) ∧ P773Polar.PolarFit f J D ((B:ℝ)*M^2/N)

private theorem both_fitted {M N H s : ℕ} {F F' : ℤ → ℝ} (hH : 2≤H) (hN : 0<N)
    (hM : H^1025 ≤ M) (hprec : 10*H^1025*M^6 ≤ N)
    (h : PolarSlice M F F' s H ((H:ℝ)*M^2/N)) :
    Fitted (squareRole F s) M N (H^1025) ∧ Fitted (squareRole F' s) M N (H^1025) := by
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hcoef : H^1024 ≤ H^1025 := by
    rw [pow_succ H 1024]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hs : (H:ℝ)^1024*(M:ℝ)^4*((H:ℝ)*M^2/N) ≤ 1/10 := calc
    _ = (H:ℝ)^1025*M^6/N := by rw [pow_succ (H:ℝ) 1024]; ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ hNr (by norm_num : (0:ℝ)<10)).mpr
      rw [one_mul,mul_comm _ 10,←mul_assoc]; exact_mod_cast hprec
  obtain ⟨J,hJ,hd,hl,D,hDp,hD,hA,hB⟩ := h.fit hH (hcoef.trans hM) (by positivity) hs
  have ht : (H:ℝ)^1024*((H:ℝ)*M^2/N) = ((H^1025:ℕ):ℝ)*M^2/N := by
    rw [Nat.cast_pow,pow_succ (H:ℝ) 1024]; ring
  rw [ht] at hA hB
  have hDZ : D ≤ ((H^1025:ℕ):ℤ) := hD.trans (by exact_mod_cast hcoef)
  have mk (f : ℕ → ℝ) (hf : P773Polar.PolarFit f J D (((H^1025:ℕ):ℝ)*M^2/N)) :
      Fitted f M N (H^1025) :=
    ⟨J,hJ,hd.trans (Nat.mul_le_mul_right _ hcoef),
     fun k hk => (hl k hk).trans (Nat.mul_le_mul_right _ hcoef),D,hDp,hDZ,hf⟩
  exact ⟨mk _ hA,mk _ hB⟩

/-- The actual square ordinates (not the ordinates multiplied by `D`) fit a
single affine function of `k²`, on many indices at the `1/N` scale. -/
private def SquareStrip (f : ℕ → ℝ) (M N P : ℕ) : Prop :=
  ∃ A ⊆ Icc 1 M, M ≤ P*A.card ∧ ∃ θ lam : ℝ, ∀ k ∈ A,
    P773Glue.ZNear (f k-θ*(k:ℝ)^2-lam) ((P:ℝ)/N)

private theorem fitted_strip {X U : Finset Point} {F : ℤ → ℝ} {M N H T s B : ℕ}
    (hx : GraphOK X N H) (hU : U.card ≤ H) (hc : Chart X U F (T*M^2)) (hs : s ≤ T)
    (hB : 2≤B) (hmenu : H^15 ≤ B) (hM : B^16384 ≤ M) (hscale : B^16384*M^16 ≤ N)
    (hf : Fitted (squareRole F s) M N B) : SquareStrip (squareRole F s) M N (B^16385) := by
  obtain ⟨J,hJ,hd,hl,D,hDp,hD,α,β,lam,hfit⟩ := hf
  let z (k : ℕ) := (D:ℝ)*squareRole F s k-α*(k:ℝ)^2-β
  have hp : 0 < B^16384 := pow_pos (by omega) _
  have hN := (Nat.mul_pos hp (pow_pos (hp.trans_le hM) 16)).trans_le hscale
  have menu : P773Comb.FiberMenu B J z := by
    intro t
    obtain ⟨V,hV,hh⟩ := square_menu hN hx hU hc hs hJ D α β t
    exact ⟨V,hV.trans hmenu,hh⟩
  obtain ⟨A,hAJ,θ,hm,ha⟩ := P773Comb.reciprocal_comb_16384 hB hM hscale J hJ hd hl z lam hfit menu
  let g (k : ℕ) := squareRole F s k-(α/(D:ℝ))*(k:ℝ)^2-(β+θ)/(D:ℝ)
  have hDn : 0 < D.toNat := by omega
  have hDz : (D.toNat:ℤ) = D := Int.toNat_of_nonneg (by omega)
  have hDr : (D.toNat:ℝ) = (D:ℝ) := by exact_mod_cast hDz
  have hDne : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hmul (k : ℕ) : (D.toNat:ℝ)*g k = z k-θ := by
    rw [hDr]; dsimp [g,z]; field_simp [hDne]; ring
  obtain ⟨A',hA',ρ,hdens,hphase⟩ := P773Comb.undo_multiplier hDn g
    (show 0 ≤ (B:ℝ)^16384/N by positivity) (fun k hk => (hmul k).symm ▸ ha k hk)
  have hcoef : B^16384 ≤ B^16385 := by
    rw [pow_succ B 16384]; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨A',hA'.trans (hAJ.trans hJ),?_,α/D,(β+θ)/D+ρ,?_⟩
  · calc M ≤ B^16384*A.card := hm
         _ ≤ B^16384*(B*A'.card) := Nat.mul_le_mul_left _ (hdens.trans (Nat.mul_le_mul_right _ (Int.toNat_le.mpr hD)))
         _ = B^16385*A'.card := by rw [←Nat.mul_assoc,←pow_succ]
  · intro k hk
    have h := hphase k hk
    dsimp only [g] at h
    rw [sub_sub] at h
    exact h.mono (div_le_div_of_nonneg_right (by exact_mod_cast hcoef) (Nat.cast_nonneg N))

/-- Count strictly ordered pairs. On the fiber of `k²-j² = d`, the divisor
`k-j` determines `k+j` (by cancellation in the product) and hence both
indices. No bound for the divisor fiber at zero is used. -/
theorem positive_square_differences {M P K : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 M)
    (hd : M ≤ P*A.card) (h2 : 2 ≤ A.card)
    (hdiv : ∀ d : ℕ, 0<d → d≤M^2 → d.divisors.card≤K) :
    ∃ L ⊆ Icc 1 (M^2), M^2 ≤ (4*P^2*K)*L.card ∧
      ∀ l ∈ L, ∃ k ∈ A, ∃ j ∈ A, j<k ∧ l=k^2-j^2 := by
  let W := (A ×ˢ A).filter (fun p => p.1<p.2)
  let diff (p : ℕ × ℕ) := p.2^2-p.1^2
  let L := W.image diff
  have pair {p : ℕ × ℕ} (hp : p ∈ W) : p.1 ∈ A ∧ p.2 ∈ A ∧ p.1<p.2 := by
    obtain ⟨hm,hlt⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,hlt⟩
  have hL : L ⊆ Icc 1 (M^2) := by
    intro l hl; obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
    obtain ⟨_,hk,hjk⟩ := pair hp
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hjk (by decide)),
      (Nat.sub_le ..).trans (Nat.pow_le_pow_left (mem_Icc.mp (hA hk)).2 2)⟩
  have factor (p : ℕ × ℕ) : diff p = (p.2-p.1)*(p.2+p.1) := by
    dsimp only [diff]; rw [Nat.sq_sub_sq,mul_comm]
  have hcount : W.card ≤ K*L.card := by
    apply card_le_mul_card_image
    intro d hdL
    obtain ⟨hdp,hdM⟩ := mem_Icc.mp (hL hdL)
    apply le_trans _ (hdiv d hdp hdM)
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.2-p.1)
    · intro p hp
      have he := (mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨_,he.symm.trans (factor p)⟩,Nat.ne_of_gt hdp⟩
    · intro p hp q hq he
      obtain ⟨hp,hdp'⟩ := mem_filter.mp hp
      obtain ⟨hq,hdq'⟩ := mem_filter.mp hq
      change p.2-p.1=q.2-q.1 at he
      have hlt := (pair hp).2.2
      have hlt' := (pair hq).2.2
      have hs : p.2+p.1=q.2+q.1 := by
        apply Nat.mul_left_cancel (Nat.sub_pos_of_lt hlt)
        calc (p.2-p.1)*(p.2+p.1) = d := (factor p).symm.trans hdp'
             _ = (q.2-q.1)*(q.2+q.1) := hdq'.symm.trans (factor q)
             _ = _ := by rw [he]
      exact Prod.ext (by omega) (by omega)
  have hc : W.card*2=A.card*(A.card-1) := by
    change ((A ×ˢ A).filter (fun p => p.1<p.2)).card*2 = _
    rw [card_product_filter_lt]; simpa using Nat.choose_succ_right_eq A.card 1
  have hquad : A.card^2 ≤ 4*W.card := calc
    _ ≤ A.card*(2*(A.card-1)) := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    _ = 2*(A.card*(A.card-1)) := by ring
    _ = _ := by rw [←hc]; ring
  refine ⟨L,hL,?_,?_⟩
  · calc M^2 ≤ (P*A.card)^2 := Nat.pow_le_pow_left hd _
         _ = P^2*A.card^2 := mul_pow ..
         _ ≤ P^2*(4*(K*L.card)) := Nat.mul_le_mul_left _ (hquad.trans (Nat.mul_le_mul_left _ hcount))
         _ = _ := by ring
  · intro l hl; obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
    obtain ⟨hj,hk,hjk⟩ := pair hp
    exact ⟨_,hk,_,hj,hjk,rfl⟩

/-- Subtract two chart points. The intercept cancels, so the affine offset in
`DenseTraces` can be taken to be zero. Every point used is in the true `G-G`. -/
private theorem square_trace {X U : Finset Point} {F : ℤ → ℝ} {M N T s P H : ℕ}
    (hc : Chart X U F (T*M^2)) (hs : s ≤ T) (hP : 2≤P) (hHP : H≤P) (hM : 2*P≤M)
    (hdiv : ∀ d : ℕ, 0<d → d≤M^2 → d.divisors.card≤H) (h : SquareStrip (squareRole F s) M N P) :
    ∃ θ : ℝ, ∃ L ⊆ Icc (-((M^2:ℕ):ℤ)) ((M^2:ℕ):ℤ), M^2 ≤ P^5*L.card ∧
      ∀ l ∈ L, ∃ p ∈ (U+(X-X))-(U+(X-X)), p.1=(s:ℤ)*l ∧
        P773Glue.ZNear (θ*l+0-p.2) (((P^5:ℕ):ℝ)/N) := by
  obtain ⟨A,hA,hd,θ,lam,he⟩ := h
  have h2 : 2 ≤ A.card := Nat.le_of_mul_le_mul_left (c:=P) (by simpa only [mul_comm P 2] using hM.trans hd) (by omega)
  obtain ⟨I,hI,hId,hrep⟩ := positive_square_differences hA hd h2 hdiv
  let L := I.image (fun l : ℕ => (l:ℤ))
  have hcard : L.card=I.card := card_image_of_injective _ Int.ofNat_injective
  have hp2 : 4 ≤ P^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left hP 2)
  have hcost : 4*P^2*H ≤ P^5 := calc
    _ ≤ P^2*P^2*P := Nat.mul_le_mul (Nat.mul_le_mul_right _ hp2) hHP
    _ = _ := by ring
  have hwidth : (P:ℝ)/N+P/N ≤ ((P^5:ℕ):ℝ)/N := by
    rw [←add_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (calc P+P = 2*P := (two_mul P).symm
                         _ ≤ P^2 := (Nat.mul_le_mul_right _ hP).trans_eq (pow_two P).symm
                         _ ≤ P^5 := Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨θ,L,?_,by rw [hcard]; exact hId.trans (Nat.mul_le_mul_right _ hcost),?_⟩
  · intro l hl; obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
    have hle := (mem_Icc.mp (hI ha)).2
    exact mem_Icc.mpr ⟨(neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _),by exact_mod_cast hle⟩
  · intro l hl; obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
    obtain ⟨k,hk,j,hj,hjk,eq⟩ := hrep a ha
    have hint : (a:ℤ) = (k:ℤ)^2-(j:ℤ)^2 := by rw [eq,Nat.cast_sub (Nat.pow_le_pow_left hjk.le 2)]; push_cast; rfl
    have hr : (a:ℝ) = (k:ℝ)^2-(j:ℝ)^2 := by exact_mod_cast hint
    refine ⟨pt F s k-pt F s j,sub_mem_sub (pt_mem hc hs (mem_Icc.mp (hA hk)).2)
      (pt_mem hc hs (mem_Icc.mp (hA hj)).2),?_,?_⟩
    · simp only [pt,Prod.fst_sub,hint,mul_sub]
    · convert ((he j hj).sub (he k hk)).mono hwidth using 1
      simp only [pt,Prod.snd_sub,Int.cast_natCast,hr]; ring

private theorem square_traces {X U : Finset Point} {F : ℤ → ℝ} {S : Finset ℕ} {M N T P H : ℕ}
    (hc : Chart X U F (T*M^2)) (hS : S ⊆ Icc 1 T) (hP : 2≤P) (hHP : H≤P) (hM : 2*P≤M)
    (hdiv : ∀ d : ℕ, 0<d → d≤M^2 → d.divisors.card≤H)
    (h : ∀ s ∈ S, SquareStrip (squareRole F s) M N P) :
    ∃ θ : ℕ → ℝ, P773Glue.DenseTraces S (M^2) (P^5) θ ((U+(X-X))-(U+(X-X))) (((P^5:ℕ):ℝ)/N) := by
  have one (s : ℕ) (hs : s ∈ S) := square_trace hc (mem_Icc.mp (hS hs)).2 hP hHP hM hdiv (h s hs)
  choose! θ hθ using one
  refine ⟨θ,?_⟩; intro s hs
  obtain ⟨L,hL,hd,hp⟩ := hθ s hs
  exact ⟨L,hL,hd,0,hp⟩

private theorem chart_diff (X U : Finset Point) :
    (U+(X-X))-(U+(X-X)) = (U-U)+(2 • X-2 • X) := by
  simp only [two_nsmul,sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,add_left_comm,add_comm]

-- These wrappers keep all comparisons at the symbolic `HPow` interface;
-- do not unfold a 16385th power to compare the exponents.
private theorem pow_mono {a b x : ℕ} (hx : 0<x) (h : a≤b) : x^a ≤ x^b := Nat.pow_le_pow_right hx h

private theorem self_pow (x : ℕ) {a : ℕ} (h : a≠0) : x ≤ x^a := Nat.le_self_pow h x

/-- Increase the allowed loss (simultaneously in cardinality and in width). -/
theorem ManyStrip.mono_power {X : Finset Point} {N K K' c d : ℕ} (h : ManyStrip X N K c)
    (hle : K^c ≤ K'^d) : ManyStrip X N K' d := by
  obtain ⟨σ,lam,hh⟩ := h
  have hw : (K:ℝ)^c/N ≤ (K':ℝ)^d/N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
  exact ⟨σ,lam,hh.trans (Nat.mul_le_mul hle (card_le_card (image_subset_image (P773Glue.strip_mono hw))))⟩

/-- End of the polar-family bridge. The exponent is uniform in the graphs,
strides, charts and scales. Only ordinary doubling of the two original graphs
and an elementary divisor bound are used; there are no input fiber bounds. -/
theorem polarFamily_to_strips (c : ℕ) (hc : 1≤c) :
    ∃ C : ℕ, 1≤C ∧ ∀ {K M N T : ℕ}, 2≤K → K^C≤M → K^C*M^16≤N → T≤(M^2)^64 →
      N≤K*T*M^2 → ∀ {X Y : Finset Point}, GraphOK X N K → GraphOK Y N K →
      PolarFamily X Y M N T K c → (∀ d : ℕ, 0<d → d≤M^2 → d.divisors.card≤K) →
      ManyStrip X N K C ∧ ManyStrip Y N K C := by
  obtain ⟨g,glue⟩ := P773Glue.gluing_of_doubling 2 2
  -- Keep `g` abstract: none of the following comparisons evaluates `K^C`.
  let e := c*1025*16385*5
  let C := e*(g+1)
  have he : 0<e := by dsimp only [e]; positivity
  refine ⟨C,Nat.mul_pos he (Nat.succ_pos _),?_⟩
  intro K M N T hK hM hscale hT hcomp X Y hx hy hfamily hdiv
  let H := K^c
  let B := H^1025
  let P := B^16385
  let R := P^5
  have KR : K^e=R := by simp only [e,R,P,B,H,pow_mul]
  have hKp : 0<K := by omega
  have hKH : K≤H := self_pow K (by omega : c≠0)
  have hHB : H≤B := self_pow H (by decide : 1025≠0)
  have hBP : B≤P := self_pow B (by decide : 16385≠0)
  have hPR : P≤R := self_pow P (by decide : 5≠0)
  have hHP := hHB.trans hBP
  have hHR := hHP.trans hPR
  have hH2 := hK.trans hKH
  have hB2 := hH2.trans hHB
  have hP2 := hB2.trans hBP
  have hR2 := hP2.trans hPR
  have hRC : R ≤ K^C := by
    rw [←KR]; exact pow_mono hKp (Nat.le_mul_of_pos_right e (Nat.succ_pos _))
  have hgC : R^g ≤ K^C := by
    rw [←KR,←pow_mul]; exact pow_mono hKp (Nat.mul_le_mul_left e (Nat.le_succ _))
  have hRM := hRC.trans hM
  have hMp : 0<M := (hKp.trans_le (hKH.trans hHR)).trans_le hRM
  have hNp := (Nat.mul_pos (pow_pos hKp C) (pow_pos hMp 16)).trans_le hscale
  have budget {n q : ℕ} (hn : n≤16) (hq : q≤K^C) : q*M^n≤N :=
    (Nat.mul_le_mul hq (pow_mono hMp hn)).trans hscale
  have hmenu : H^15 ≤ B := pow_mono (hKp.trans_le hKH) (show 15≤1025 by decide)
  have hcomb : B^16384 ≤ P := pow_mono (hKp.trans_le (hKH.trans hHB)) (show 16384≤16385 by decide)
  have hcombC := (hcomb.trans hPR).trans hRC
  have h10B : 10*B ≤ P := calc
    _ ≤ B^4*B := Nat.mul_le_mul_right _ ((by decide : 10≤2^4).trans (Nat.pow_le_pow_left hB2 _))
    _ = B^5 := rfl
    _ ≤ _ := pow_mono (hKp.trans_le (hKH.trans hHB)) (show 5≤16385 by decide)
  have h2pow : P^2 ≤ R := pow_mono (hKp.trans_le (hKH.trans hHP)) (show 2≤5 by decide)
  have h2M : 2*P ≤ M := ((Nat.mul_le_mul_right _ hP2).trans_eq (pow_two P).symm).trans (h2pow.trans hRM)
  have hQ : R^g ≤ M^2 := (hgC.trans hM).trans (self_pow M (by decide : 2≠0))
  have hNQ : (M^2)^2*R^g ≤ N := by
    rw [←pow_mul,mul_comm]; exact budget (by decide) hgC
  obtain ⟨F,F',U,U',hU,hU',hchart,hchart',S,hS,hSd,hsl⟩ := hfamily
  have fit (s : ℕ) (hs : s ∈ S) :
      Fitted (squareRole F s) M N B ∧ Fitted (squareRole F' s) M N B := by
    apply both_fitted hH2 hNp ((hBP.trans hPR).trans hRM) (budget (by decide) ((h10B.trans hPR).trans hRC))
    simpa only [H,Nat.cast_pow] using hsl s hs
  -- One role, always glued back into its *own* original graph.
  have role (Z V : Finset Point) (f : ℤ → ℝ) (hz : GraphOK Z N K) (hV : V.card ≤ H)
      (hchartZ : Chart Z V f (T*M^2)) (hf : ∀ s ∈ S, Fitted (squareRole f s) M N B) : ManyStrip Z N K C := by
    have hstrip (s : ℕ) (hs : s ∈ S) : SquareStrip (squareRole f s) M N P :=
      fitted_strip (hz.mono hKH) hV hchartZ (mem_Icc.mp (hS hs)).2 hB2 hmenu (hcombC.trans hM)
        (budget le_rfl hcombC) (hf s hs)
    obtain ⟨θ,htr⟩ := square_traces hchartZ hS hP2 hHP h2M (fun d hp hm => (hdiv d hp hm).trans hKH) hstrip
    have hV' : (V-V).card ≤ R := card_sub_le.trans ((Nat.mul_le_mul (hV.trans hHP) (hV.trans hHP)).trans
      ((pow_two P).ge.trans h2pow))
    have hzr := hz.mono (hKH.trans hHR)
    have h : ManyStrip Z N R g := glue hR2 hQ hT hNQ
      (hcomp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hKH.trans hHR)))) hS
      (hSd.trans (Nat.mul_le_mul_right _ hHR)) htr (chart_diff Z V).subset hV' hzr.2.1 hzr.2.2.1 hzr.2.2.2
    exact h.mono_power hgC
  exact ⟨role X U F hx hU hchart (fun s hs => (fit s hs).1),
    role Y U' F' hy hU' hchart' (fun s hs => (fit s hs).2)⟩

#print axioms polarFamily_to_strips

end
end P773FamilyStrip
