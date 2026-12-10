import Submission.RichLineBins
import FormalConjecturesForMathlib.Geometry.Metric

/-! # Energy of retained segments via line charts

This packages the finite bookkeeping shared by the plane and the two-sphere.
For every two retained congruent segments the chart must exhibit at least one
motion. One motion is assigned to each pair; no multiplicity is lost even
when there would have been more choices. -/

noncomputable section
namespace Erdos1083.SegmentEnergy
open scoped Finset BigOperators

abbrev Pt := Fin 3 → ℝ

variable {X ι κ : Type*}

def On (base dir : ι → Pt) (p : Pt) (z : ι) : Prop := ∃ t : ℝ, base z + t • dir z = p

/-- The incident labels at a motion. -/
def star (L : Finset ι) (base dir : ι → Pt) (p : Pt) : Finset ι := by
  classical exact L.filter (On base dir p)

@[simp] lemma mem_star {L : Finset ι} {base dir : ι → Pt} {p z} :
    z ∈ star L base dir p ↔ z ∈ L ∧ On base dir p z := by classical simp [star]

/-- Distinct ordered labels meeting somewhere of degree strictly less than `s`. -/
def lowEdges (L : Finset ι) (base dir : ι → Pt) (s : ℕ) : Finset (ι × ι) := by
  classical exact L.offDiag.filter (fun z ↦ ∃ p, On base dir p z.1 ∧ On base dir p z.2 ∧
    (star L base dir p).card < s)

@[simp] lemma mem_lowEdges {L : Finset ι} {base dir : ι → Pt} {s z} :
    z ∈ lowEdges L base dir s ↔ z.1 ∈ L ∧ z.2 ∈ L ∧ z.1 ≠ z.2 ∧ ∃ p,
      On base dir p z.1 ∧ On base dir p z.2 ∧ (star L base dir p).card < s := by
  classical simp [lowEdges,and_assoc]

private theorem collisions_lower [DecidableEq κ] (S : Finset κ) (D : Finset ι) (len : ι → κ)
    (hs : ∀ z ∈ D, len z ∈ S) :
    D.card^2 ≤ S.card*((D ×ˢ D).filter fun z : ι×ι ↦ len z.1 = len z.2).card := by
  classical
  let f i := (D.filter fun x ↦ len x = i).card
  let Z := (D ×ˢ D).filter fun z ↦ len z.1 = len z.2
  have hD : D.card = ∑ i ∈ S, f i := Finset.card_eq_sum_card_fiberwise hs
  have hZ : Z.card = ∑ i ∈ S, (f i)^2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ι×ι ↦ len z.1) (s:=Z) (t:=S)
      (fun z hz ↦ hs _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)]
    apply Finset.sum_congr rfl; intro i _
    let A := D.filter (fun x ↦ len x=i)
    have hz : Z.filter (fun z ↦ len z.1=i) = A ×ˢ A := by
      ext ⟨x,y⟩; simp [Z,A]; aesop
    rw [hz,Finset.card_product,sq]
  change D.card^2 ≤ S.card*Z.card
  rw [hD,hZ]
  exact sq_sum_le_card_mul_sum_sq

/-- Master finite chart theorem. `D` is a set of retained ordered physical
segments on `P`; their lengths need merely map into a finite palette. The
same-site nonzero and equal-length motions are encoded in `hcover`. The low
motion count is exposed exactly as `lowEdges`. -/
theorem good_energy (P : Finset X) (D : Finset (X×X)) (hD : D ⊆ P.offDiag)
    (len : X×X → κ) (S : Finset κ) (hS : ∀ z ∈ D, len z ∈ S)
    (base dir : (X×X) → Pt) (T : ℕ)
    (hcover : ∀ u ∈ D, ∀ w ∈ D, len u=len w →
      ∃ p, On base dir p (u.1,w.1) ∧ On base dir p (u.2,w.2))
    (hstar : ∀ p, (star (P ×ˢ P) base dir p).card ≤ P.card)
    (huniq : ∀ z ∈ P ×ˢ P, ∀ z' ∈ P ×ˢ P, ∀ p q, p ≠ q →
      On base dir p z → On base dir q z → On base dir p z' → On base dir q z' → z=z')
    (hclip : ∀ p, ∀ U ⊆ star (P ×ˢ P) base dir p, ∀ w : Pt, w ≠ 0 →
      (∀ z ∈ U, ∑ i, w i * dir z i = 0) → T < U.card →
      ∀ z ∈ U, ∀ z' ∈ U, (z.1,z'.1) ∉ D) :
    D.card^2 ≤ S.card * ((lowEdges (P ×ˢ P) base dir (4*T)).card +
      ((Nat.log 2 P.card + 1)*(Nat.log 2 (P.card^2) + 1))*(80000*P.card^3)) := by
  classical
  let L := P ×ˢ P
  let I := star L base dir
  let C := (D ×ˢ D).filter (fun z ↦ len z.1 = len z.2)
  let sw := Equiv.prodProdProdComm X X X X
  let Z := C.map sw.toEmbedding
  have hZ {u : (X×X)×(X×X)} : u ∈ Z →
      (u.1.1,u.2.1) ∈ D ∧ (u.1.2,u.2.2) ∈ D ∧ len (u.1.1,u.2.1)=len (u.1.2,u.2.2) := by
    rintro hu
    obtain ⟨⟨⟨a,c⟩,b,d⟩,hc,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨hd,he⟩ := Finset.mem_filter.mp hc
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hd
    exact ⟨ha,hb,he⟩
  have hh (u) (hu : u ∈ Z) := hcover _ (hZ hu).1 _ (hZ hu).2.1 (hZ hu).2.2
  choose! point hits using hh
  let G := Z.image point
  let H := G.filter (fun p ↦ 4*T ≤ (I p).card)
  let E (p : Pt) := Z.filter (fun z ↦ point z = p)
  have hmeta {z} (hz : z ∈ Z) : z.1 ∈ L ∧ z.2 ∈ L ∧ z.1 ≠ z.2 := by
    obtain ⟨ha,hc,hne⟩ := Finset.mem_offDiag.mp (hD (hZ hz).1)
    obtain ⟨hb,hd,-⟩ := Finset.mem_offDiag.mp (hD (hZ hz).2.1)
    exact ⟨Finset.mem_product.mpr ⟨ha,hb⟩,Finset.mem_product.mpr ⟨hc,hd⟩,fun he ↦ hne (congrArg (a₁:=z.1) (a₂:=z.2) (fun x : X×X ↦ x.1) he)⟩
  have hpair {p z} (hz : z ∈ E p) : z.1 ∈ I p ∧ z.2 ∈ I p := by
    obtain ⟨hu,hpt⟩ := Finset.mem_filter.mp hz
    subst p
    exact ⟨mem_star.mpr ⟨(hmeta hu).1,(hits z hu).1⟩,mem_star.mpr ⟨(hmeta hu).2.1,(hits z hu).2⟩⟩
  have hH := RichLineBins.clipped_rich_bound H L base dir I E P.card T (by simp [L,sq])
    (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2,hstar p⟩)
    (fun _ _ _ h ↦ Finset.mem_product.mpr (hpair h)) (fun _ _ _ h ↦ (mem_star.mp h).1)
    (fun _ _ _ h ↦ (mem_star.mp h).2)
    (fun l hl l' hl' p _ q _ hne h1 h2 h3 h4 ↦ huniq l hl l' hl' p q hne
      (mem_star.mp h1).2 (mem_star.mp h2).2 (mem_star.mp h3).2 (mem_star.mp h4).2)
    (fun p _ U hu w hw hv hU z hz ↦ not_and_or.mp (fun he ↦
      hclip p U hu w hw hv hU z.1 he.1 z.2 he.2 (hZ (Finset.mem_filter.mp hz).1).1))
  let Low := Z.filter (fun u ↦ ¬(4*T ≤ (I (point u)).card))
  have hLow : Low ⊆ lowEdges L base dir (4*T) := by
    intro u hu
    obtain ⟨hZ,hlo⟩ := Finset.mem_filter.mp hu
    exact mem_lowEdges.mpr ⟨(hmeta hZ).1,(hmeta hZ).2.1,(hmeta hZ).2.2,
      point u,(hits u hZ).1,(hits u hZ).2,lt_of_not_ge hlo⟩
  have heq : ∑ p ∈ H, (E p).card = (Z.filter (fun u ↦ 4*T ≤ (I (point u)).card)).card := by
    rw [show (∑ p ∈ H, (E p).card) = (Z.filter (fun u ↦ point u ∈ H)).card from Finset.sum_card_fiberwise_eq_card_filter ..]
    congr 1
    apply Finset.filter_congr
    intro z hz
    exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem point hz,h⟩⟩
  have hcover' : Z.card = Low.card + ∑ p ∈ H, (E p).card := by
    rw [heq, add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm
  have hlower : D.card^2 ≤ S.card*Z.card := by
    simpa only [Z,Finset.card_map,C] using collisions_lower S D len hS
  rw [hcover'] at hlower
  exact hlower.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Finset.card_le_card hLow) hH))

/-- A fixed pruning threshold suffices in dimension two. The estimates
`3·10⁶n²/t + 4nM` for discarded pairs and `M ≤ 2(s+1)` for each carrier
imply either a linear palette bound or at least half of all ordered pairs
remain. The displayed inequality allows a larger cutoff as well. -/
theorem many_good_or_small (n s d bad M : ℕ) (hpart : n*n = n + d + bad)
    (hm : M ≤ 2*(s+1))
    (hb : (bad : ℝ) ≤ 3000000*(n:ℝ)^2/100000000 + 4*n*M) :
    n ≤ 32*(s+1) ∨ n^2 ≤ 2*d := by
  by_cases hs : n ≤ 32*(s+1)
  · exact Or.inl hs
  apply Or.inr
  have hn : (32:ℝ)*((s:ℝ)+1) < n := by exact_mod_cast lt_of_not_ge hs
  have hpart' : (n:ℝ)*(n:ℝ) = (n:ℝ) + d + bad := by exact_mod_cast hpart
  have hm' : (M:ℝ) ≤ 2*((s:ℝ)+1) := by exact_mod_cast hm
  have hs0 : (0:ℝ) ≤ s := by positivity
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hn1 : (32:ℝ) ≤ n := by linarith
  exact_mod_cast (show (n:ℝ)^2 ≤ 2*(d:ℝ) by
    nlinarith only [hb,hpart',mul_nonneg hn0 (sub_nonneg.mpr hm'),
      mul_nonneg hn0 (sub_nonneg.mpr hn.le),mul_nonneg hn0 (sub_nonneg.mpr hn1)])

/-- Specialization with an actual subset of discarded off-diagonal pairs. -/
theorem many_good_or_small_finset [DecidableEq X] (P : Finset X) (B : Finset (X×X)) (hB : B ⊆ P.offDiag)
    (s M : ℕ) (hm : M ≤ 2*(s+1))
    (hb : (B.card : ℝ) ≤ 3000000*(P.card:ℝ)^2/100000000 + 4*P.card*M) :
    P.card ≤ 32*(s+1) ∨ P.card^2 ≤ 2*(P.offDiag \ B).card := by
  classical
  apply many_good_or_small _ _ _ _ M _ hm hb
  have h := Finset.card_sdiff_add_card_eq_card hB
  rw [Finset.offDiag_card] at h
  have hnn : P.card ≤ P.card * P.card := by
    cases h : P.card with | zero => simp | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-- Cancel the three-dimensional motion count against the fourth power of the
point count; no divisions or losses from integer rounding. -/
theorem palette_linear_log (n s d low K : ℕ) (hgood : n^2 ≤ 2*d)
    (hlow : low ≤ K*n^3)
    (henergy : d^2 ≤ s*(low + ((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1))*(80000*n^3))) :
    n ≤ 4*s*(K+80000*((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1))) := by
  by_cases hn : n=0
  · simp [hn]
  let H := (Nat.log 2 n+1)*(Nat.log 2 (n^2)+1)
  change n ≤ 4*s*(K+80000*H)
  apply Nat.le_of_mul_le_mul_right (c:=n^3) _ (pow_pos (Nat.pos_of_ne_zero hn) _)
  calc
    n*n^3 = (n^2)*(n^2) := by ring
    _ ≤ (2*d)*(2*d) := Nat.mul_le_mul hgood hgood
    _ = 4*(d^2) := by ring
    _ ≤ 4*(s*(low+H*(80000*n^3))) := Nat.mul_le_mul_left _ henergy
    _ ≤ 4*(s*(K*n^3+H*(80000*n^3))) := by gcongr
    _ = _ := by ring

/-- Polynomial absorption of the two logarithmic losses. This interface is
uniform in all finite point sets, and works for the easy large-carrier case
and the sparse-carrier estimate from `palette_linear_log` at once. -/
theorem uniform_palette (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n s : ℕ, (n ≤ 32*(s+1) ∨
      n ≤ 4*s*(K+80000*((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1)))) →
      (n:ℝ) ≤ C*((s:ℝ)+1)^(1+ε) := by
  let θ := ε/(1+ε)
  have hθ : 0 < θ := div_pos hε (by linarith)
  let a := θ/2
  have ha : 0<a := half_pos hθ
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (a*Real.log 2)⁻¹
  have hA : 0 < A := inv_pos.mpr (mul_pos ha h2)
  let c := (K:ℝ)+80000*((A+1)*(2*A+1))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨max 32 ((4*c)^(1+ε)),le_trans (by norm_num) (le_max_left ..),?_⟩
  intro n s H
  set y : ℝ := s+1
  have hy : 1 ≤ y := by dsimp only [y]; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have he : 0 < 1+ε := by linarith
  have hyPow : 0 ≤ y^(1+ε) := Real.rpow_nonneg (by linarith) _
  rcases H with H | H
  · have h : (n:ℝ) ≤ 32*y := by dsimp only [y]; exact_mod_cast H
    refine h.trans <| mul_le_mul (le_max_left ..) ?_ (by linarith) (le_trans (by norm_num) (le_max_left ..))
    simpa using (Real.rpow_le_rpow_of_exponent_le hy (by linarith : (1:ℝ) ≤ 1+ε))
  by_cases hn : n=0
  · rw [hn,Nat.cast_zero]; exact mul_nonneg (le_trans (by norm_num) (le_max_left ..)) hyPow
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let X := (n:ℝ)^a
  have hX : 1 ≤ X := Real.one_le_rpow hn1 ha.le
  have hlog : Real.logb 2 n ≤ A*X := by
    unfold Real.logb
    calc _ ≤ ((n:ℝ)^a/a)/Real.log 2 := by gcongr; exact Real.log_le_rpow_div hn0.le ha
         _ = _ := by dsimp [A,X]; ring
  have l₁ : (Nat.log 2 n : ℝ) ≤ A*X :=
    (by simpa using Real.natLog_le_logb n 2 : (Nat.log 2 n:ℝ) ≤ Real.logb 2 n).trans hlog
  have l₂ : (Nat.log 2 (n^2) : ℝ) ≤ 2*A*X := by
    have h := Real.natLog_le_logb (n^2) 2
    push_cast at h
    rw [Real.logb_pow] at h
    norm_num at h
    linarith
  have hl₁ : (Nat.log 2 n:ℝ)+1 ≤ (A+1)*X := by linarith
  have hl₂ : (Nat.log 2 (n^2):ℝ)+1 ≤ (2*A+1)*X := by linarith
  have hl := mul_le_mul hl₁ hl₂ (by positivity) (by positivity)
  have hxx : X*X=(n:ℝ)^θ := by
    change (n:ℝ)^a*(n:ℝ)^a=(n:ℝ)^θ
    rw [← Real.rpow_add hn0]
    congr 1; dsimp [a]; ring
  have hnθ : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow hn1 hθ.le
  have habs : (K:ℝ)+80000*(((Nat.log 2 n:ℝ)+1)*((Nat.log 2 (n^2):ℝ)+1)) ≤ c*(n:ℝ)^θ := by
    calc _ ≤ (K:ℝ)*(n:ℝ)^θ+80000*(((A+1)*X)*((2*A+1)*X)) := by gcongr; exact le_mul_of_one_le_right (by positivity) hnθ
         _ = _ := by rw [← hxx]; dsimp [c]; ring
  have H' : (n:ℝ) ≤ 4*(s:ℝ)*((K:ℝ)+80000*(((Nat.log 2 n:ℝ)+1)*((Nat.log 2 (n^2):ℝ)+1))) := by exact_mod_cast H
  have hprod : (n:ℝ)^(1-θ)*(n:ℝ)^θ ≤ (4*c*y)*(n:ℝ)^θ := by
    calc _ = (n:ℝ) := by rw [← Real.rpow_add hn0]; ring_nf; simp
         _ ≤ _ := H'.trans (mul_le_mul_of_nonneg_left habs (by positivity))
         _ ≤ _ := by dsimp [y]; nlinarith [Real.rpow_nonneg hn0.le θ, mul_nonneg hc (Real.rpow_nonneg hn0.le θ)]
  have hsub := le_of_mul_le_mul_right hprod (Real.rpow_pos_of_pos hn0 θ)
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hsub he.le
  rw [← Real.rpow_mul hn0.le, show (1-θ)*(1+ε)=1 by dsimp [θ]; field_simp; ring, Real.rpow_one,
      Real.mul_rpow (mul_nonneg (by norm_num) hc) (by linarith)] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hyPow)

/-- Pack the numerical results: the constant depends only on `K` (the
low-motion estimate at the fixed carrier cutoff) and the desired exponent.
All hypotheses below are the exact finite chart and rich-carrier outputs. -/
theorem cap_of_counts (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n s d bad M low : ℕ,
    n*n = n+d+bad → M ≤ 2*(s+1) →
    (bad:ℝ) ≤ 3000000*(n:ℝ)^2/100000000 + 4*n*M →
    low ≤ K*n^3 → d^2 ≤ s*(low + ((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1))*(80000*n^3)) →
    (n:ℝ) ≤ C*((s:ℝ)+1)^(1+ε) := by
  obtain ⟨C,hC,H⟩ := uniform_palette K hε
  refine ⟨C,hC,?_⟩
  intro n s d bad M low hp hm hb hl he
  apply H
  exact (many_good_or_small n s d bad M hp hm hb).imp_right
    (fun h ↦ palette_linear_log n s d low K h hl he)

end Erdos1083.SegmentEnergy
