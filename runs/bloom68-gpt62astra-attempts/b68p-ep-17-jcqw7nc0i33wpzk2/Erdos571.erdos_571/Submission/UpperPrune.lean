import Submission.UpperHeavy

namespace E571.UpperProof
open Finset

/-- Delete heavy blocks simultaneously at all offsets of one length. The old
family (not the thinned one) is used to test heaviness. Thus all proper-block
bounds are available when applying the scaffold. -/
theorem prune_step {F : Frame} {k j h M L : ℕ} (hj : 2 ≤ j) (hjl : j ≤ k+1) (hjh : j≤h) :
    ∃ L' D₀ : ℕ, ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ},
    D₀ ≤ D → (∀ v, G.degree v ≤ D) → ¬F.Anchored k G → ∀ S : Finset (Tuple W h), (∀ p∈S, Valid G p) →
    Fintype.card W*D^h ≤ M*S.card → Light S (j-1) L → ∃ R ⊆ S, Fintype.card W*D^h ≤ (2*M)*R.card ∧ Light R j L' := by
  classical
  obtain ⟨J,D₀,hJ⟩ := heavy_forces F k j (M*(2*(h+1))) L hj hjl
  refine ⟨max L J,D₀+1,?_⟩
  intro W _ _ G _ D hD hd hn S hs hc hl
  let I := Fin (h-j+1)
  let f (i : I) (p : Tuple W h) := slice p i.val j (by dsimp [I] at i;omega)
  let A (i : I) := img S (f i)
  let bad (i : I) := S.filter (fun p => f i p ∈ heavy (A i) J)
  let R := S.filter (fun p => ∀ i, p ∉ bad i)
  have hRS : R⊆S := filter_subset ..
  refine ⟨R,hRS,?_,?_⟩
  · suffices S.card ≤ 2*R.card by exact hc.trans ((Nat.mul_le_mul_left _ this).trans_eq (by ring))
    by_contra! hsmall
    let Q := S\R
    obtain ⟨i,_,hmax⟩ := (univ : Finset I).exists_max_image (fun i => (bad i).card) univ_nonempty
    have hQ : Q.card ≤ (h+1)*(bad i).card := by
      have hb := count_cover (s := Q) (idx := (univ : Finset I)) bad (by
        intro p hp; obtain ⟨hm,hr⟩ := mem_sdiff.mp hp
        by_contra! hh; exact hr (mem_filter.mpr ⟨hm,fun i => hh i (mem_univ _)⟩)) hmax
      simp only [card_univ,Fintype.card_fin,I] at hb; exact hb.trans (Nat.mul_le_mul_right _ (by omega))
    have hsq : S.card ≤ 2*Q.card := by have := card_sdiff_add_card_eq_card hRS; change Q.card+R.card=S.card at this;omega
    have hbad : (bad i).card ≤ (heavy (A i) J).card*D^(h-j) := by
      have h := slice_factor hd (bad i) (fun p hp => (hs _ (mem_filter.mp hp).1).2) i.val j (by dsimp [I] at i;omega)
      refine h.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      rintro _ hm; obtain ⟨p,hp,rfl⟩ := mem_img.mp hm; exact (mem_filter.mp hp).2
    apply hn (hJ G D (by omega) hd (A i) (by rintro _ hm; obtain ⟨p,hp,rfl⟩ := mem_img.mp hm; exact (hs _ hp).slice _ _ _) (light_blocks hl _ _ _) ?_)
    apply Nat.le_of_mul_le_mul_right (c := D^(h-j)) _ (pow_pos (by omega) _)
    calc Fintype.card W*D^j*D^(h-j) = Fintype.card W*D^h := by rw [Nat.mul_assoc,←pow_add,show j+(h-j)=h by omega]
         _ ≤ _ := hc.trans (Nat.mul_le_mul_left _ (hsq.trans (Nat.mul_le_mul_left _ (hQ.trans (Nat.mul_le_mul_left _ hbad)))))
         _ = _ := by ring
  · intro a t hat ht htj
    rcases htj.lt_or_eq with hlt|rfl
    · exact tame_mono (hl _ _ _ ht (by omega)) (blocks_mono hRS ..) (le_max_left ..)
    let i : I := ⟨a,by omega⟩
    intro x y
    by_cases hxy : (ends (A i) x y).card ≤ J
    · refine (card_le_card ?_).trans (hxy.trans (le_max_right ..))
      intro q hq; obtain ⟨hm,hx,hy⟩ := mem_ends.mp hq; exact mem_ends.mpr ⟨blocks_mono hRS _ _ _ hm,hx,hy⟩
    · suffices ends (blocks R a t hat) x y = ∅ by simp [this]
      apply eq_empty_iff_forall_notMem.mpr; intro q hq
      obtain ⟨hm,hx,hy⟩ := mem_ends.mp hq; obtain ⟨p,hp,rfl⟩ := mem_img.mp hm
      have he : f i p ∈ A i := mem_img.mpr ⟨p,hRS hp,rfl⟩
      exact (mem_filter.mp hp).2 i (mem_filter.mpr ⟨hRS hp,mem_heavy.mpr ⟨he,by change first (f i p)=x at hx; change last (f i p)=y at hy; rw [hx,hy];omega⟩⟩)

/-- All thresholds are chosen uniformly, before the host graph. -/
theorem make_light (F : Frame) (k h M : ℕ) (t : ℕ) (ht : t≤k+1) (hh : t≤h) :
    ∃ M' L D₀ : ℕ, ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ},
    D₀ ≤ D → (∀ v, G.degree v ≤ D) → ¬F.Anchored k G → ∀ S : Finset (Tuple W h), (∀ p∈S, Valid G p) →
    Fintype.card W*D^h ≤ M*S.card → ∃ R ⊆ S, Fintype.card W*D^h ≤ M'*R.card ∧ Light R t L := by
  induction t with
  | zero =>
    refine ⟨M,1,0,?_⟩; intro W _ _ G _ D _ _ _ S _ hc
    exact ⟨S,Subset.rfl,hc,fun _ _ _ ht ht' => by omega⟩
  | succ t ih =>
    by_cases h₀ : t=0
    · subst t; refine ⟨M,1,0,?_⟩; intro W _ _ G _ D _ _ _ S _ hc
      refine ⟨S,Subset.rfl,hc,?_⟩; intro a t h ht ht'
      obtain rfl : t=1 := by omega
      exact tame_one _
    obtain ⟨A,L,d,hA⟩ := ih (by omega) (by omega)
    obtain ⟨L',d',hp⟩ := prune_step (F:=F) (j := t+1) (h:=h) (M:=A) (L:=L) (by omega) ht hh
    refine ⟨2*A,L',max d d',?_⟩; intro W _ _ G _ D hD hd hn S hs hc
    obtain ⟨R,hR,hc,hl⟩ := hA G ((le_max_left ..).trans hD) hd hn S hs hc
    obtain ⟨P,hP,hc',hl'⟩ := hp G ((le_max_right ..).trans hD) hd hn R (fun p hp => hs _ (hR hp)) hc (by simpa using hl)
    exact ⟨P,hP.trans hR,hc',hl'⟩
end E571.UpperProof
