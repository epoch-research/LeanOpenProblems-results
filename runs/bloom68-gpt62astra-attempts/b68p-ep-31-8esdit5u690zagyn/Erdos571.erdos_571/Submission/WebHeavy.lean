import Submission.WebCore
import Submission.WebSegments

/-! The heavy-interval lemma. The capped families may be arbitrary, not necessarily
all admissible paths of the graph. The constants are chosen before the host. -/
namespace Erdos571.Work.WebCount
open Finset Classical
noncomputable section
variable {U : Type} {G : SimpleGraph U}

/-- Keep endpoints with many partners while losing at most half the required mass. -/
private theorem trim (R : Finset (U × U)) (V Y : Finset U) {J P N : ℕ} (hP : 0 < P)
    (hR : R ⊆ V ×ˢ Y) (hsize : V.card*Y.card ≤ P*N) (hcnt : N ≤ J*R.card) :
    ∃ R' ⊆ R, N ≤ 2*J*R'.card ∧ ∀ e ∈ R', V.card ≤ (2*J*P) * (V.filter fun x => (x,e.2) ∈ R).card := by
  let T := 2*J*P
  let good := fun y => V.card ≤ T * (V.filter fun x => (x,y) ∈ R).card
  let B := R.filter fun e => ¬ good e.2
  have hm : ∀ e ∈ B, e.2 ∈ Y := fun e he => (mem_product.mp (hR (mem_filter.mp he).1)).2
  have hb : ∀ y ∈ Y, T*(fib B Prod.snd y).card ≤ V.card := by
    intro y _
    by_cases h : good y
    · have he : fib B Prod.snd y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro e he
        exact (mem_filter.mp (mem_fib.mp he).1).2 ((mem_fib.mp he).2 ▸ h)
      simp [he]
    · apply le_trans ?_ (Nat.le_of_lt (lt_of_not_ge h))
      apply Nat.mul_le_mul_left; apply card_le_card_of_injOn Prod.fst
      · intro e he; obtain ⟨hb,eq⟩ := mem_fib.mp he; have ha := (mem_filter.mp hb).1
        exact mem_filter.mpr ⟨(mem_product.mp (hR ha)).1, by simpa [← eq] using ha⟩
      · intro e he f hf eq; exact Prod.ext eq ((mem_fib.mp he).2.trans (mem_fib.mp hf).2.symm)
  have hdel : T*B.card ≤ P*N := calc
    T*B.card = ∑ y ∈ Y,T*(fib B Prod.snd y).card := by
      rw [← mul_sum]; exact congrArg (T * ·) (card_eq_sum_card_fiberwise hm)
    _ ≤ ∑ _ ∈ Y,V.card := sum_le_sum hb
    _ = V.card*Y.card := by simp [mul_comm]
    _ ≤ _ := hsize
  have hb' : 2*J*B.card ≤ N := Nat.le_of_mul_le_mul_left (c := P) (by calc
    P*(2*J*B.card) = T*B.card := by dsimp [T]; ring
    _ ≤ _ := hdel) hP
  refine ⟨R \ B,sdiff_subset,?_,?_⟩
  · have hc := Nat.mul_le_mul_left J (card_le_card_sdiff_add_card (s := R) (t := B)); rw [Nat.mul_add] at hc; nlinarith
  · intro e he; by_contra h; exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩)

/-- Finish a rich core by selecting the other hub and its terminals. -/
private theorem full_of_core {k s j F f : ℕ} (hj : j ≤ k+1) (A : Finset (Seq U))
    (hr : ∀ p ∈ A, Route G j p) (hp : Proper A j F) (u : U) (X : Finset U)
    (hX : X.card = s) (hN : ∀ x ∈ X, G.Adj u x)
    (C : Core G (budget k s+(k+1)+3))
    (hC : ∀ y ∈ C.side false, ∀ x ∈ X, rich A j f (x,y))
    (hf : (budget k s+(k+1))*j*(F*F) ≤ f) : ∃ w : Web G k, w.Full s := by
  let h := k+1-j
  let Z := insert u X
  have hZ : Z.card ≤ s+1 := by simpa [Z,hX] using card_insert_le u X
  obtain ⟨v,hv,hv'⟩ := fresh (V := C.side (!(parity h))) (T := Z) (lt_of_lt_of_le (by dsimp [budget]; omega) (C.size _))
  let N := (C.side (parity h)).filter (G.Adj v)
  have hdeg := C.deg _ v hv; simp only [Bool.not_not] at hdeg
  obtain ⟨Y,hY,hYc⟩ := exists_subset_card_eq (s := N \ Z) (n := s) (by
    have := card_le_card_sdiff_add_card (s := N) (t := Z); change _ ≤ N.card at hdeg
    dsimp [budget] at hdeg; omega)
  have hYn (y) (hy : y ∈ Y) := mem_filter.mp (mem_sdiff.mp (hY hy)).1
  have hYz (y) (hy : y ∈ Y) := mem_sdiff.mp (hY hy) |>.2
  have sep : Disjoint X Y := disjoint_left.mpr (fun x hx hy => hYz x hy (mem_insert_of_mem hx))
  have hvz : v ≠ u ∧ v ∉ X := by simpa [Z] using hv'
  apply full_of_flex (Ne.symm hvz.1) X Y hX hYc sep hvz.2 (fun hu => hYz u hu (mem_insert_self ..)) hN (fun y hy => (hYn y hy).2)
  intro x hx y hy T hT
  have extn := C.stretch (Q := budget k s+(k+1)) (by omega) x (j := j) (by
    intro z hz _ Z' hZ'; exact rich_avoids hr hp (hC z hz x hx) Z' ((by gcongr : Z'.card*j*(F*F) ≤ (budget k s+(k+1))*j*(F*F)).trans hf))
    h y (hYn y hy).1 (fun e => disjoint_left.mp sep hx (e ▸ hy)) T (by dsimp [h]; omega)
  simpa only [show j+h = k+1 by dsimp [h]; omega] using extn

/-- If a positive fixed fraction of all possible j-paths is heavy, there is a full web.
The bound F applies only to *proper* intervals in the given family. -/
theorem heavy_estimate (k s K B F m : ℕ) (hK : 0 < K) (hB : 0 < B) (hF : 0 < F) (hj : m+1 ≤ k+1) :
    ∃ D f : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] (d : ℕ),
    D ≤ d → 0 < Fintype.card U → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
    ∀ A : Finset (Seq U), (∀ p ∈ A, Route G (m+1) p) → Proper A (m+1) F →
    Fintype.card U*d^(m+1) ≤ B*(heavy A (m+1) f).card → ∃ w : Web G k, w.Full s := by
  let j := m+1
  let J := B*F; let P₀ := K^j; let T := 2*J*P₀; let E := (2*T)^s
  let Q := budget k s+(k+1); let M := Q+3
  let f := max (Q*j*(F*F)) (E*((M+M*F)*P₀)*(2*J))
  refine ⟨2*T*s+1,f,?_⟩
  intro U _ G _ d hD hn hd A hr hp hh
  let Δ := K*d
  have hΔ : ∀ v, G.degree v ≤ Δ := fun v => (hd v).2
  have hT : 0 < T := by dsimp [T,P₀,J]; positivity
  have hP₀ : 0 < P₀ := pow_pos hK j
  have hdpos : 0 < d := by omega
  let H := heavy A j f
  have hHA : H ⊆ A := filter_subset ..
  obtain ⟨w,_,hw⟩ := largest H (univ : Finset U) (fun p => p 1)
    (card_pos.mp (by simpa using hn)) (by simp)
  let S := fib H (fun p => p 1) w
  have hS (p : Seq U) (hm : p ∈ S) := mem_fib.mp hm
  have hSA : S ⊆ A := fun p hm => hHA (hS p hm).1
  have hc : d^j ≤ B*S.card := Nat.le_of_mul_le_mul_left (c := Fintype.card U) (by
    rw [card_univ] at hw; calc
      Fintype.card U*d^j ≤ B*H.card := hh
      _ ≤ B*(Fintype.card U*S.card) := Nat.mul_le_mul_left _ hw
      _ = _ := by ring) hn
  let V := G.neighborFinset w
  let R := S.image (ends j)
  let Y := R.image Prod.snd
  have hV (p : Seq U) (hm : p ∈ S) : p 0 ∈ V := (G.mem_neighborFinset ..).mpr
    ((hS p hm).2 ▸ ((hr p (hSA hm)).edge 0 (by omega)).symm)
  have hR : R ⊆ V ×ˢ Y := by
    intro e he; obtain ⟨p,hm,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨hV _ hm,mem_image_of_mem _ he⟩
  have hrich (e) (he : e ∈ R) : rich A j f e := by
    obtain ⟨p,hm,rfl⟩ := mem_image.mp he; exact (mem_filter.mp (hS p hm).1).2
  have hcount : S.card ≤ R.card*F := by
    apply count_le S R (ends j) (fun p hm => mem_image_of_mem _ hm); intro e _
    let Z := fib S (ends j) e
    have hZ (p) (hm : p ∈ Z) := mem_fib.mp hm
    have hz' : Z ⊆ A := fun p hm => hSA (hZ p hm).1
    apply le_trans ?_ ((hp 1 m (by omega) (by omega)).on_family hz' w e.2
      (fun p hm => (hS p (hZ p hm).1).2) (fun p hm => by rw [Nat.add_comm]; exact congrArg Prod.snd (hZ p hm).2))
    apply card_le_card_of_injOn (seg 1 m) (fun _ hm => mem_image_of_mem _ hm)
    exact fun p h₁ q h₂ he => suffix_inj (hr _ (hz' h₁)) (hr _ (hz' h₂))
      (congrArg Prod.fst ((hZ p h₁).2.trans (hZ q h₂).2.symm)) he
  have hcnt : d^j ≤ J*R.card := hc.trans (by calc
    B*S.card ≤ B*(R.card*F) := Nat.mul_le_mul_left _ hcount
    _ = _ := by dsimp [J]; ring)
  let Suf := S.image (seg 1 m)
  have hSuf : Suf.card ≤ Δ^m := count_start hΔ Suf (fun q hq => by
    obtain ⟨p,hm,rfl⟩ := mem_image.mp hq; exact (hr _ (hSA hm)).seg 1 m (by omega)) w (by
    intro q hq; obtain ⟨p,hm,rfl⟩ := mem_image.mp hq; simpa using (hS p hm).2)
  have hY : Y.card ≤ Δ^m := by
    apply le_trans (card_le_card ?_) (card_image_le.trans hSuf : (Suf.image (fun p => p m)).card ≤ Δ^m)
    intro y hy; obtain ⟨e,he,rfl⟩ := mem_image.mp hy; obtain ⟨p,hm,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨seg 1 m p,mem_image_of_mem _ hm,by simp [ends,j,Nat.add_comm]⟩
  have hVcard : d ≤ V.card ∧ V.card ≤ Δ := by simpa [V] using hd w
  have hpow : Δ*Δ^m = P₀*d^j := by dsimp [P₀,Δ,j]; rw [← Nat.mul_pow, pow_succ']
  have hprod := (Nat.mul_le_mul hVcard.2 hY).trans hpow.le
  obtain ⟨R',hR',hrc,hdense⟩ := trim R V Y hP₀ hR hprod hcnt
  let A' := A.filter fun p => ends j p ∈ R'
  have hA' (p) (ha : p ∈ A') := mem_filter.mp ha
  have hmass : R'.card*(f+1) ≤ A'.card := by
    apply count_ge A' R' (ends j); intro e he
    apply le_trans (hrich e (hR' he) : f+1 ≤ _) (card_le_card ?_)
    intro p hm; obtain ⟨ha,eq⟩ := mem_fib.mp hm; exact mem_fib.mpr ⟨mem_filter.mpr ⟨ha,eq ▸ he⟩,eq⟩
  obtain ⟨X,hX,hXs,P,hP,hkeep,hcommon⟩ := common_partners A' V (fun p x => (x,p j) ∈ R) s T hT (by omega)
    (fun p hm => by convert hdense _ (hA' p hm).2 using 1 <;> congr!)
  have hPA : P ⊆ A := fun p hm => (hA' p (hP hm)).1
  have hPR (p) (hm : p ∈ P) := hR' (hA' p (hP hm)).2
  let key := seg (U := U) 0 m
  have hlast (p : Seq U) : (key p) m = p m := by simp [key]
  have hkeys : (P.image key).card ≤ P₀*d^j := by
    apply le_trans (route_count hΔ V m _ (by
      intro q hq; obtain ⟨p,hm,rfl⟩ := mem_image.mp hq; exact (hr _ (hPA hm)).seg _ _ (by omega)) (by
      intro q hq; obtain ⟨p,hm,rfl⟩ := mem_image.mp hq; simpa [key,ends] using (mem_product.mp (hR (hPR p hm))).1))
    exact (Nat.mul_le_mul_right _ hVcard.2).trans hpow.le
  have hpairs : (P.image (ends j)).card ≤ P₀*d^j := by
    apply le_trans (card_le_card (t := V ×ˢ Y) ?_); · rwa [card_product]
    intro e he; obtain ⟨p,hm,rfl⟩ := mem_image.mp he; exact hR (hPR p hm)
  have h₁ (t : Seq U × U) : (fib P (fun a => (key a, (ends j a).2)) t).card ≤ 1 := by
    apply card_le_one.mpr; intro p hm q hn; obtain ⟨hm,he⟩ := mem_fib.mp hm; obtain ⟨hn,hf⟩ := mem_fib.mp hn
    exact prefix_inj (hr _ (hPA hm)) (hr _ (hPA hn)) (congrArg Prod.snd (he.trans hf.symm)) (congrArg Prod.fst (he.trans hf.symm))
  have h₂ (t : (U × U) × U) : (fib P (fun a => (ends j a,(key a) m)) t).card ≤ F := by
    let Z := fib P (fun a => (ends j a,(key a) m)) t
    have hZ (p) (hm : p ∈ Z) := mem_fib.mp hm
    have hz' : Z ⊆ A := fun p hm => hPA (hZ p hm).1
    apply le_trans ?_ ((hp 0 m (by omega) (by omega)).on_family hz' t.1.1 t.2
      (fun p hm => congrArg (fun e : (U × U) × U => e.1.1) (hZ p hm).2)
      (fun p hm => by simpa [key] using congrArg Prod.snd (hZ p hm).2))
    apply card_le_card_of_injOn key (fun _ hm => mem_image_of_mem _ hm)
    exact fun p h₁ q h₂ he => prefix_inj (hr _ (hz' h₁)) (hr _ (hz' h₂))
      (congrArg (fun e : (U × U) × U => e.1.2) ((hZ p h₁).2.trans (hZ q h₂).2.symm)) he
  obtain ⟨C,hC⟩ := core_of_labels P key (ends j) (fun p => p m) Prod.snd M F h₁ h₂
    (fun p hm => by rw [hlast]; exact (hr _ (hPA hm)).edge m (by omega)) (by
    by_contra! hle
    have hh : P.card ≤ ((M+M*F)*P₀)*d^j := calc
      P.card ≤ M*(P.image key).card + M*F*(P.image (ends j)).card := by convert hle using 1 <;> congr!
      _ ≤ M*(P₀*d^j) + M*F*(P₀*d^j) := Nat.add_le_add (Nat.mul_le_mul_left _ hkeys) (Nat.mul_le_mul_left _ hpairs)
      _ = _ := by ring
    have hle' : E*P.card ≤ R'.card*f := calc
      E*P.card ≤ E*(((M+M*F)*P₀)*d^j) := Nat.mul_le_mul_left _ hh
      _ ≤ E*(((M+M*F)*P₀)*(2*J*R'.card)) := by gcongr
      _ = R'.card*(E*((M+M*F)*P₀)*(2*J)) := by ring
      _ ≤ R'.card*f := Nat.mul_le_mul_left _ (le_max_right ..)
    have hpos : 0 < R'.card := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hrc; omega
    have bad := hmass.trans (hkeep.trans hle'); rw [Nat.mul_succ] at bad; omega)
  refine full_of_core (j := j) (f := f) hj A hr hp w X hXs (fun x hx => (G.mem_neighborFinset ..).mp (hX hx)) C ?_ (le_max_left ..)
  intro y hy x hx; obtain ⟨p,hm,rfl⟩ := mem_image.mp (hC hy); exact hrich _ (hcommon p hm x hx)

end
end Erdos571.Work.WebCount
