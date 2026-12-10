import Submission.UpperScaffold
import Submission.UpperRect

namespace E571.UpperProof
open Finset

noncomputable def heavy {W : Type*} {j : ℕ} (S : Finset (Tuple W j)) (J : ℕ) := by
  classical exact S.filter (fun p => J < (ends S (first p) (last p)).card)
@[simp] theorem mem_heavy {W : Type*} {j J : ℕ} {S : Finset (Tuple W j)} {p : Tuple W j} :
    p ∈ heavy S J ↔ p ∈ S ∧ J < (ends S (first p) (last p)).card := by classical simp [heavy]

/-- If too many paths of the first uncontrolled length are heavy, they force the
entire anchored layout. The density parameter `M` is fixed *before* `J`. -/
theorem heavy_forces (F : Frame) (k j M L : ℕ) (hj : 2 ≤ j) (hjl : j ≤ k+1) :
    ∃ J D₀ : ℕ, ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
    D₀ ≤ D → (∀ v, G.degree v ≤ D) → ∀ S : Finset (Tuple W j), (∀ p∈S, Valid G p) → Light S (j-1) L →
    Fintype.card W * D^j ≤ M * (heavy S J).card → F.Anchored k G := by
  classical
  let s := width F k j
  let g := 2*(M*L)*(4*(M*L))^s
  let J := (j+1)*budget F k j*(L*L) + fanCost F k j * g
  refine ⟨J,4*(M*L)*s + g*s + 1,?_⟩
  intro W _ _ G _ D hD hd S hs hl hh
  have hdpos : 0<D := by omega
  let H := heavy S J
  let sec (p : Tuple W j) := p ⟨1,by omega⟩
  obtain ⟨w,_,hw⟩ := exists_large_fiber (s := H) (f := sec) (t := (univ : Finset W)) univ_nonempty (fun _ _ => mem_univ _)
  let P := H.filter (fun p => sec p = w)
  have hPc : D^j ≤ M*P.card := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card W) _ Fintype.card_pos
    calc Fintype.card W * D^j ≤ _ := hh
         _ ≤ _ := Nat.mul_le_mul_left M hw
         _ = _ := by simp only [card_univ]; change M * (Fintype.card W * P.card) = _; ring
  have hps {p} (h : p∈P) : p∈S := (mem_heavy.mp (mem_filter.mp h).1).1
  have hpw {p} (h : p∈P) : sec p=w := (mem_filter.mp h).2
  let pair (p : Tuple W j) := (first p,last p)
  let E := img P pair
  let U := G.neighborFinset w
  let V := img P last
  let cut (t : ℕ) (ht : 1+t≤j) (p : Tuple W j) := slice p 1 t ht
  have cut_bound (t : ℕ) (ht : 1+t≤j) : (img P (cut t ht)).card ≤ D^t := start_count hd _
    (by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; exact (hs _ (hps hp)).2.slice _ _ _) w
    (by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; exact hpw hp)
  let suffix := cut (j-1) (by omega)
  have hlast (p : Tuple W j) : last (suffix p) = last p := by apply congrArg p; apply Fin.ext; simp [suffix,cut,slice,last];omega
  have hV : V.card ≤ D^(j-1) := by
    calc V.card ≤ (img (img P suffix) last).card := card_le_card (by
           rintro z hz; obtain ⟨p,hp,rfl⟩ := mem_img.mp hz; exact mem_img.mpr ⟨_,mem_img.mpr ⟨p,hp,rfl⟩,hlast _⟩)
         _ ≤ _ := card_image_le.trans (cut_bound _ _)
  have hE : P.card ≤ E.card * L := by
    apply count_fibers (f := pair) (fun _ hp => mem_img.mpr ⟨_,hp,rfl⟩)
    intro v _; refine le_trans ?_ (hl 1 (j-1) (by omega) (by omega) le_rfl w v.2)
    apply count_maps (f := suffix)
    · intro p hp; obtain ⟨hm,he⟩ := mem_filter.mp hp
      exact mem_ends.mpr ⟨mem_img.mpr ⟨p,hps hm,rfl⟩,hpw hm,(hlast _).trans (congrArg Prod.snd he)⟩
    · intro p hp q hq e; funext i
      by_cases h0 : i.val = 0
      · have hi : i=0 := Fin.ext h0; subst i; exact congrArg Prod.fst ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      · have hi : 1+(i.val-1)=i.val := by omega
        simpa only [suffix,cut,slice,hi,Fin.eta] using congrFun e ⟨i.val-1,by omega⟩
  have hem (v) (hv : v ∈ E) : v.1 ∈ U ∧ v.2 ∈ V := by
    obtain ⟨p,hp,rfl⟩ := mem_img.mp hv
    refine ⟨(G.mem_neighborFinset _ _).mpr ?_,mem_img.mpr ⟨p,hp,rfl⟩⟩
    rw [←hpw hp]; exact ((hs _ (hps hp)).2 ⟨0,by omega⟩).symm
  have hrect : D^(j-1)*D ≤ M*L*E.card := by
    calc D^(j-1)*D = D^j := by rw [←pow_succ,show j-1+1=j by omega]
         _ ≤ _ := hPc.trans (Nat.mul_le_mul_left _ hE)
         _ = _ := by ring
  obtain ⟨A,Z,hA,hZ,hac,hzc,hAZ⟩ := rectangle U V E hem D (D^(j-1)) (M*L) s hdpos (pow_pos hdpos _) (hd w) hV hrect (by omega)
  let predPath := cut (j-2) (by omega)
  let preds := img (img P predPath) last
  have hpreds : preds.card ≤ D^(j-2) := card_image_le.trans (cut_bound _ _)
  have hadj (z) (hz : z∈Z) : ∃ v ∈ preds, G.Adj v z := by
    obtain ⟨p,hp,rfl⟩ := mem_img.mp (hZ hz)
    refine ⟨_,mem_img.mpr ⟨_,mem_img.mpr ⟨p,hp,rfl⟩,rfl⟩,?_⟩
    convert (hs p (hps hp)).2 ⟨j-1,by omega⟩ using 2 <;> apply congrArg p <;> apply Fin.ext <;> simp [last,predPath,cut,slice] <;> omega
  choose! pr hpr hpr' using hadj
  have hzpos : Z.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hdpos _).trans_le hzc))
  obtain ⟨z₀,hz₀⟩ := hzpos
  obtain ⟨v,_,hvc⟩ := exists_large_fiber (s := Z) (f := pr) (t := preds) ⟨pr z₀,hpr _ hz₀⟩ hpr
  let B := Z.filter (fun z => pr z = v)
  have hlarge : s ≤ B.card := by
    have hgd : D ≤ g*B.card := by
      apply Nat.le_of_mul_le_mul_right (c := D^(j-2)) _ (pow_pos hdpos _)
      calc D*D^(j-2) = D^(j-1) := by rw [←pow_succ',show j-2+1=j-1 by omega]
           _ ≤ _ := hzc.trans (Nat.mul_le_mul_left g (hvc.trans (Nat.mul_le_mul_right _ hpreds)))
           _ = _ := by change g*(D^(j-2)*B.card) = _;ring
    by_contra! hc; have := Nat.mul_le_mul_left g hc.le; omega
  have hsV : Fintype.card F.V ≤ s := by dsimp [s,width];omega
  let sides (b : Bool) := bif b then Z else A
  apply scaffold (F := F) hd (by omega : 0<j) hjl sides
  · intro b; cases b
    · exact hac.ge
    · exact hlarge.trans (card_filter_le ..)
  · intro b; cases b
    · exact ⟨w,A,Subset.rfl,hsV.trans hac.ge,fun u hu => (G.mem_neighborFinset _ _).mp (hA hu)⟩
    · exact ⟨v,B,filter_subset ..,hsV.trans hlarge,fun z hz => (mem_filter.mp hz).2 ▸ hpr' z (mem_filter.mp hz).1⟩
  · intro u hu z hz
    obtain ⟨p,hp,he⟩ := mem_img.mp (hAZ _ hu _ hz)
    apply flexible hs hl
    have hh := (mem_heavy.mp (mem_filter.mp hp).1).2
    change (first p,last p) = (u,z) at he; obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (Nat.le_add_right ..).trans_lt hh
  · intro u hu
    let R := S.filter (fun p => first p = u ∧ last p ∈ Z)
    refine ⟨R,fun p hp => ⟨hs _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩,?_⟩
    have hh (z) (hz : z∈Z) : J+1 ≤ (R.filter (fun p => last p=z)).card := by
      obtain ⟨p,hp,he⟩ := mem_img.mp (hAZ _ hu _ hz)
      have hc := (mem_heavy.mp (mem_filter.mp hp).1).2
      change (first p,last p) = (u,z) at he; obtain ⟨e1,e2⟩ := Prod.mk.inj he
      rw [e1,e2] at hc
      apply hc.trans_le (card_le_card ?_); intro q hq; obtain ⟨hm,he,he'⟩ := mem_ends.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,he,he' ▸ hz⟩,he'⟩
    have hcard := sum_le_sum hh
    rw [←card_eq_sum_card_fiberwise (s := R) (t := Z) (f := last) (fun p hp => (mem_filter.mp hp).2.2)] at hcard
    simp only [sum_const,Nat.nsmul_eq_mul] at hcard
    calc fanCost F k j * D^(j-1) ≤ _ := Nat.mul_le_mul_left _ hzc
         _ = Z.card*(fanCost F k j*g) := by change _*(g*Z.card)=_;ring
         _ ≤ Z.card*J := Nat.mul_le_mul_left _ (Nat.le_add_left ..)
         _ < _ := (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (card_pos.mpr (show Z.Nonempty from ⟨z₀,hz₀⟩))).trans_le hcard
end E571.UpperProof
