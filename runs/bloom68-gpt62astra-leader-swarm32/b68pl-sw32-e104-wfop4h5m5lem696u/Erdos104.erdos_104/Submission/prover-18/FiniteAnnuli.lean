import Submission.StateCohorts
import Submission.IsolatedPly

/-! Finite planar annulus catalogs with bounded enlarged overlap. -/
noncomputable section

namespace Erdos104.FiniteAnnuli
open Finset CompressedNet StateCohorts IsolatedPly

/-- An indexed annulus; bounds are checked on active windows. -/
structure Lens where
  o : ℂ
  r : ℝ
  R : ℝ

def Lens.contains (w : Lens) (z : ℂ) := w.r ≤ dist z w.o ∧ dist z w.o ≤ w.R
def Lens.guard (L : ℝ) (w : Lens) (z : ℂ) := w.r ≤ L*dist z w.o ∧ dist z w.o ≤ L*w.R

/-- Replace a ball by a positive-inner-radius displaced annulus. This does not drop
the ball center, even if that center is one of the actual level labels. -/
private def displaced (q : ℂ) (t : ℝ) : Lens := ⟨q + ((2*t : ℝ):ℂ), t, 3*t⟩

private lemma offset (q : ℂ) {t : ℝ} (ht : 0 ≤ t) : dist q (displaced q t).o = 2*t := by
  simp [displaced,dist_eq_norm,ht]

private lemma displaced_contains (q y : ℂ) {t : ℝ} (ht : 0 ≤ t) (hy : dist y q ≤ t) :
    (displaced q t).contains y := by
  have h0 := offset q ht
  have h1 := dist_triangle q y (displaced q t).o
  rw [dist_comm q y] at h1
  constructor <;> dsimp only [displaced] at * <;>
    linarith [dist_triangle y q (q+((2*t:ℝ):ℂ))]

private lemma displaced_guard (q y : ℂ) {t L : ℝ} (ht : 0 ≤ t) (hy : Lens.guard L (displaced q t) y) :
    dist y q ≤ (3*L+2)*t := by
  have h := hy.2; change dist y (displaced q t).o ≤ L*(3*t) at h
  have ht' := dist_triangle y (displaced q t).o q
  rw [dist_comm (displaced q t).o q,offset q ht] at ht'
  linarith

abbrev Raw := (ℂ × ℕ) ⊕ ℂ

/-- Family of bounded catalogs and a lower bound on their total population. -/
structure Family (L : ℝ) (C : Finset ℂ) (k N E P : ℕ) where
  W : Finset Raw
  win : Raw → Lens
  catalog : Raw → Finset ℂ
  number : W.card*k ≤ N*C.card
  size : ∀ w ∈ W, (catalog w).card ≤ E*k
  sub : ∀ w ∈ W, catalog w ⊆ C
  valid : ∀ w ∈ W, 0 < (win w).r ∧ (win w).r ≤ (win w).R
  assigned : ∀ w ∈ W, ∀ z ∈ catalog w, (win w).contains z
  population : C.card ≤ 2*(∑ w ∈ W,(catalog w).card)
  ply : ∀ z, (W.filter (fun w => (win w).r ≤ L*dist z (win w).o ∧ dist z (win w).o ≤ L*(win w).R)).card ≤ P

private lemma assemble {C S : Finset ℂ} {L b B : ℝ} {k A h h' F M M' : ℕ}
    (D : Data C S b k A) (hS : k*S.card ≤ C.card) (hk : 2 ≤ k) (hL : 1 ≤ L)
    (hb : 10*(3*L+2) ≤ b) (hB : 20*b*L+2 ≤ B) (hstep : B ≤ 2^h')
    (fpack : Packs ℂ B F) (hh : 12*(3*L+2)^2 ≤ (2:ℝ)^h)
    (pack : Packs ℂ (3*b*L) M) (pack' : Packs ℂ (3*b+(3*L+2)) M') :
    Nonempty (Family L C k (2 + (A+1)*(F*h')) (A+1) ((M+M'*A)*(h+1))) := by
  classical
  let U := C \ S
  let cuts (p : ℂ) := (range D.m).filter fun j => p ∈ crowded D.N D.r B j
  have crowS {j : ℕ} {p : ℂ} (hp : p ∈ crowded D.N D.r B j) : p ∈ S :=
    D.net_subset j (mem_crowded.mp hp).1
  have cutCount : ∑ p ∈ S, (cuts p).card ≤ F*h'*S.card := by
    have eq : (∑ p ∈ S,(cuts p).card) = ∑ j ∈ range D.m, (crowded D.N D.r B j).card := by
      simp only [cuts,card_filter]; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
      rw [← card_filter]; congr 1; ext p; simp only [mem_filter,and_iff_right_iff_imp]; exact crowS
    rw [eq]
    exact (crowded_total D.N D.nested D.hr D.net_sep hstep fpack (by linarith [mul_nonneg (by linarith : 0≤b) (by linarith : 0≤L)]) D.m).trans
      (Nat.mul_le_mul_left _ (card_le_card (D.net_subset 0)))
  obtain ⟨G,chunk,lo,hi,part⟩ := RunChunks.exists_partition U S D.pivot D.level cuts
    (by omega : 0<k) D.pivot_mem D.level_lt (A:=A) (fun p _ j _ _ => D.cap p j)
  let V := D.centers.filter fun z => D.level z ∈ cuts (D.pivot z)
  have Vsub : V ⊆ D.centers := filter_subset _ _
  have VU : V ⊆ U := Vsub.trans D.centers_subset
  have Vnum : V.card ≤ A*(∑ p ∈ S, (cuts p).card) := by
    rw [card_eq_sum_card_fiberwise (t:=S) (f:=D.pivot) (fun z hz => D.pivot_mem z (VU hz)), mul_sum]
    refine sum_le_sum fun p _ => card_le_mul_card_image_of_maps_to (f:=D.level) ?_ A ?_
    · intro z hz; obtain ⟨hz,hp⟩ := mem_filter.mp hz
      exact hp ▸ (mem_filter.mp hz).2
    · intro j hj
      refine (card_le_card ?_).trans (D.center_cap Vsub j p)
      intro y hy; obtain ⟨hy,hj⟩ := mem_filter.mp hy; obtain ⟨hy,hp⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,hj,hp⟩
  let t := scale D.r
  let ball (q : ℂ) := fiber U q (t (D.level q))
  let closed (g : ℂ × ℕ) : Lens := ⟨g.1,b*t (lo g),3*b*t (hi g)⟩
  let W := G.disjSum V
  let win : Raw → Lens := Sum.elim closed (fun q => displaced q (t (D.level q)))
  let list : Raw → Finset ℂ := Sum.elim chunk ball
  have tpos := scale_pos D.hr
  have bp : 0 < b := by linarith
  have cover : U ⊆ (G.biUnion chunk) ∪ (V.biUnion ball) := by
    intro x hx
    by_cases hc : D.level x ∈ cuts (D.pivot x)
    · obtain ⟨q,hq,hxq⟩ := D.Q_cover (D.level x) (D.pivot x) x (mem_cohort.mpr ⟨hx,rfl,rfl⟩)
      obtain ⟨_,hpq,hjq⟩ := mem_cohort.mp (D.Q_subset _ _ hq)
      have hqV : q ∈ V := mem_filter.mpr ⟨D.mem_centers_of_mem_Q hq,by simpa only [hpq,hjq] using hc⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,hqV,mem_fiber.mpr ⟨hx,by simpa only [t,hjq,dist_comm q x] using hxq⟩⟩)
    · apply mem_union_left; rw [part.cover]; exact mem_filter.mpr ⟨hx,hc⟩
  have bhit (q : ℂ) (hq : q ∈ V) : (ball q).card ≤ k :=
    (D.ball_card _ _ q (D.mem_centers.mp (Vsub hq)).2).le
  refine ⟨⟨W,win,list,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · dsimp only [W]; rw [card_disjSum,Nat.add_mul]
    have hU := card_le_card (sdiff_subset : U ⊆ C)
    have cs := (Nat.mul_le_mul_left k cutCount).trans_eq (by ring : k*(F*h'*S.card)=F*h'*(k*S.card))
    have csk := cs.trans (Nat.mul_le_mul_left _ hS)
    have vs : V.card*k ≤ A*(k*∑ p ∈ S, (cuts p).card) := (Nat.mul_le_mul_right k Vnum).trans_eq (by ring)
    have hG := part.group_count
    rw [Nat.mul_add] at hG
    nlinarith only [hS,hU,csk,hG,vs,Nat.mul_le_mul_left A csk]
  · intro a ha; cases a with
    | inl g => exact part.chunk_size _ (inl_mem_disjSum.mp ha)
    | inr q => exact (bhit q (inr_mem_disjSum.mp ha)).trans (by nlinarith)
  · intro a ha y hy; cases a with
    | inl g => exact (mem_sdiff.mp ((part.mem_chunk g y).mp hy).1).1
    | inr q => exact (mem_sdiff.mp (mem_fiber.mp hy).1).1
  · intro a ha; cases a with
    | inl g =>
      obtain h := part.lo_le_hi (inl_mem_disjSum.mp ha)
      change 0 < b*t (lo g) ∧ b*t (lo g) ≤ (3*b)*t (hi g)
      refine ⟨mul_pos bp (tpos _),(mul_le_mul_of_nonneg_left (scale_mono D.hr.le h) bp.le).trans ?_⟩
      nlinarith [mul_pos bp (tpos (hi g))]
    | inr q => exact ⟨tpos _,by change t _ ≤ 3 * t _; linarith [tpos (D.level q)]⟩
  · intro a ha z hz; cases a with
    | inl g =>
      have hz' := (part.mem_chunk g z).mp hz
      have hp : D.pivot z = g.1 := congrArg Prod.fst hz'.2.2
      obtain ⟨h1,h2⟩ := mem_Icc.mp (part.chunk_levels g z hz)
      change b*t (lo g) ≤ dist z g.1 ∧ dist z g.1 ≤ 3*b*t (hi g)
      rw [← hp]; exact ⟨(mul_le_mul_of_nonneg_left (scale_mono D.hr.le h1) bp.le).trans
        ((D.lower z hz'.1).trans (D.d_le_pivot z hz'.1)), (D.near z hz'.1).trans
        (mul_le_mul_of_nonneg_left (scale_mono D.hr.le h2) (by positivity))⟩
    | inr q => exact displaced_contains q z (tpos _).le ((dist_comm z q) ▸ (mem_fiber.mp hz).2)
  · dsimp only [W]; rw [sum_disjSum]
    have hN := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
    have hU := card_sdiff_add_card_eq_card D.hSC
    change U.card + S.card = C.card at hU
    change C.card ≤ 2*((∑ g ∈ G, (chunk g).card)+∑ q ∈ V, (ball q).card)
    nlinarith only [hU,hS,hN,Nat.mul_le_mul_right S.card hk]
  · intro y
    have hLp : 1 ≤ 3*L+2 := by linarith
    have hh' : 12*L^2 ≤ (2:ℝ)^h := (show 12*L^2 ≤ 12*(3*L+2)^2 by nlinarith only [hL,sq_nonneg L]).trans hh
    have ann := partition_annular_ply S D.hS D.N (D.net_subset 0) D.nested D.hr hL (by linarith : 10*L≤b) hB
      D.net_cover D.net_sep hh' pack part D.active (fun p _ j hj hc => mem_filter.mpr ⟨mem_range.mpr hj,hc⟩) y
    have balls := crowded_ball_ply S D.N D.hr hLp hb D.net_sep hh pack' V D.level D.pivot id
      (fun q hq => D.active q (VU hq)) (fun q hq => by simpa only [id_eq,dist_comm (D.pivot q) q] using D.near q (VU hq))
      (fun q hq => D.sample_band q (VU hq)) (fun q _ => D.center_cap Vsub _ _) y
    have sub : (W.filter (fun w => (win w).r ≤ L * dist y (win w).o ∧ dist y (win w).o ≤ L * (win w).R)) ⊆
        (annularHits G Prod.fst lo hi D.r b L y).disjSum (V.filter fun q => dist y q ≤ (3*L+2)*t (D.level q)) := by
      intro w hw; obtain ⟨hw,hg⟩ := mem_filter.mp hw; cases w with
      | inl g =>
        refine inl_mem_disjSum.mpr (mem_annularHits.mpr ⟨inl_mem_disjSum.mp hw,?_⟩)
        exact ⟨hg.1,by dsimp only [win,Sum.elim_inl,closed] at hg; change _ ≤ 3*b*L*t (hi g); linarith⟩
      | inr q => exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨inr_mem_disjSum.mp hw,displaced_guard q y (tpos _).le hg⟩)
    refine (card_le_card sub).trans ?_; rw [card_disjSum,Nat.add_mul]
    exact Nat.add_le_add ann balls

/-- Finite annulus catalogs with uniformly bounded closed guard ply and strictly
positive inner radius. The initial labels may have arbitrarily many scales. -/
theorem exists_windows (L : ℝ) (hL : 1 ≤ L) : ∃ s : ℕ, 0 < s ∧
    ∀ K : ℕ, 0 < K → ∀ C : Finset ℂ, s*K ≤ C.card →
      ∃ j : ℕ, ∃ w : Fin j → Lens, ∃ labels : Fin j → Finset ℂ,
      j*K ≤ s*C.card ∧
      (∀ i, (labels i).card ≤ s*K ∧ labels i ⊆ C ∧ 0 < (w i).r ∧ (w i).r ≤ (w i).R ∧
        ∀ z ∈ labels i, (w i).contains z) ∧
      C.card ≤ s*(∑ i,(labels i).card) ∧
      ∀ z, (univ.filter fun i => (w i).r ≤ L*dist z (w i).o ∧ dist z (w i).o ≤ L*(w i).R).card ≤ s := by
  classical
  let b := 10*(3*L+2)
  let B := 20*b*L+2
  obtain ⟨A,packA⟩ := complex_packing (3*b)
  obtain ⟨M,packM⟩ := complex_packing (3*b*L)
  obtain ⟨M',packM'⟩ := complex_packing (3*b+(3*L+2))
  obtain ⟨F,packF⟩ := complex_packing B
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (12*(3*L+2)^2) (by norm_num : (1:ℝ)<2)
  obtain ⟨h',hh'⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ)<2)
  let N := 2+(A+1)*(F*h')
  let P := (M+M'*A)*(h+1)
  let s := 2+2*(A+1)+N+P
  have h2 : 2 ≤ s := by dsimp [s]; omega
  have hE : (A+1)*2 ≤ s := by dsimp [s]; omega
  have hN : N ≤ s := by dsimp [s]; omega
  have hP : P ≤ s := by dsimp [s]; omega
  refine ⟨s,by omega,fun K hK C hC => ?_⟩
  have hkC : 2*K ≤ C.card := (Nat.mul_le_mul_right K h2).trans hC
  obtain ⟨S,hS,⟨D⟩⟩ := exists_data C (show 10≤b by dsimp [b]; linarith) (by omega : 0<2*K) hkC packA
  obtain ⟨Z⟩ := assemble D hS (by omega) hL (le_refl _) (le_refl _) hh'.le packF hh.le packM packM'
  let e := (Fintype.equivFin Z.W).symm
  let j := Fintype.card Z.W
  let g (i : Fin j) := (e i).val
  have mem (i : Fin j) : g i ∈ Z.W := (e i).property
  have sums (f : Raw → ℕ) : ∑ i : Fin j, f (g i) = ∑ w ∈ Z.W, f w :=
    (e.sum_comp (fun x : Z.W => f x.val)).trans (sum_coe_sort Z.W f)
  refine ⟨j, Z.win ∘ g, Z.catalog ∘ g, ?_,?_,?_,?_⟩
  · calc j*K = Z.W.card*K := by simp [j]
         _ ≤ Z.W.card*(2*K) := by gcongr; omega
         _ ≤ s*C.card := Z.number.trans (Nat.mul_le_mul_right C.card hN)
  · intro i
    refine ⟨(Z.size _ (mem i)).trans ?_,Z.sub _ (mem i),(Z.valid _ (mem i)).1,(Z.valid _ (mem i)).2,Z.assigned _ (mem i)⟩
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right K hE
  · simp only [Function.comp_apply]; rw [sums (fun w => (Z.catalog w).card)]
    exact Z.population.trans (Nat.mul_le_mul_right _ h2)
  · intro z; rw [card_filter]
    let pred (w : Raw) := (Z.win w).r ≤ L*dist z (Z.win w).o ∧ dist z (Z.win w).o ≤ L*(Z.win w).R
    change (∑ i : Fin j, if pred (g i) then 1 else 0) ≤ s
    rw [sums (fun w => if pred w then 1 else 0),←card_filter]
    exact (Z.ply z).trans hP

end Erdos104.FiniteAnnuli
