import Submission.WebHeavy

/-! Ascending induction on interval length. At a stage the admissible family for
an interval is the shadow of the surviving long paths at that position. This is
why the heavy estimate was formulated for arbitrary capped families. -/
namespace Erdos571.Work.WebCount
open Classical Finset
noncomputable section
variable {U : Type}

private theorem cap_after_delete {S T : Finset (Seq U)} {a j f : ℕ} (hsub : T ⊆ S)
    (h : ∀ p ∈ T, seg a j p ∉ heavy (S.image (seg a j)) j f) : Bounded T a j f := by
  intro e; by_cases he : rich (S.image (seg a j)) j f e
  · have eq : fib (T.image (seg a j)) (ends j) e = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro q hq
      obtain ⟨hm,eq⟩ := mem_fib.mp hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      exact h p hp (mem_filter.mpr ⟨mem_image_of_mem _ (hsub hp),eq ▸ he⟩)
    simp [eq]
  · exact (card_le_card (fib_mono (image_subset_image hsub) _ e)).trans (le_of_not_gt he)

/-- With no full web, a fixed positive proportion of all long paths survives, with
uniform endpoint fiber bounds simultaneously at every position up to length m. -/
theorem light_families (k s K : ℕ) (hK : 0 < K) (m : ℕ) (hm : m ≤ k+1) :
    ∃ D B F : ℕ, 0 < B ∧ 0 < F ∧ ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] (d : ℕ),
    D ≤ d → 0 < Fintype.card U → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → (¬∃ w : Web G k, w.Full s) →
    ∃ S : Finset (Seq U), (∀ p ∈ S, Route G (k+3) p) ∧ Fintype.card U*d^(k+3) ≤ B*S.card ∧
      ∀ a j, j ≤ m → a+j ≤ k+3 → Bounded S a j F := by
  let L := k+3
  induction m with
  | zero =>
    refine ⟨2*L,2^L,1,by positivity,by decide,?_⟩
    intro U _ G _ d hD _ hd _
    obtain ⟨S,hr,hc⟩ := many_routes (fun v => (hd v).1) L
    refine ⟨S,hr,?_,?_⟩
    · calc Fintype.card U*d^L ≤ Fintype.card U*(2*(d-L))^L := by gcongr; omega
           _ = 2^L * (Fintype.card U*(d-L)^L) := by rw [Nat.mul_pow]; ring
           _ ≤ _ := Nat.mul_le_mul_left _ hc
    · intro a j hj _; have e : j = 0 := by omega
      subst j; exact bounded_zero S a
  | succ m ih =>
    obtain ⟨D,B,F,hB,hF,ih⟩ := ih (by omega)
    let j := m+1
    let W := 2*B*(L+1)
    let J := W*K^(L-j)
    have hJ : 0 < J := by dsimp [J,W]; positivity
    obtain ⟨D',f,hheavy⟩ := heavy_estimate k s K J F m hK hJ hF hm
    refine ⟨max 1 (max D D'),2*B,max F f,by positivity,hF.trans_le (le_max_left ..),?_⟩
    intro U _ G _ d hD hn hd hfree
    obtain ⟨S,hr,hc,hcap⟩ := ih U G d (by omega) hn hd hfree
    have hdpos : 0 < d := by omega
    let I := range (L-j+1)
    let A := fun a => S.image (seg a j)
    let H := fun a => heavy (A a) j f
    let Bad := fun a => S.filter fun p => seg a j p ∈ H a
    let Z := I.biUnion Bad
    have hjL : j ≤ L := by dsimp [j,L]; omega
    have hsmall (a) (ha : a ∈ I) : W*(Bad a).card ≤ Fintype.card U*d^L := by
      have ha' := mem_range.mp ha; have haj : a+j ≤ L := by omega
      have hA : ∀ q ∈ A a, Route G j q := by
        intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; exact (hr _ hp).seg _ _ haj
      have hproper : Proper (A a) j F := by
        intro b n hnj hbn; exact bounded_seg hbn (hcap _ _ (by dsimp [j] at hnj; omega) (by dsimp [L] at haj; omega))
      have he : J*(H a).card < Fintype.card U*d^j := lt_of_not_ge (fun hh =>
        hfree (hheavy U G d (by omega) hn hd (A a) hA hproper hh))
      have hbad : (Bad a).card ≤ (H a).card * (K*d)^(L-j) := by
        apply count_le (Bad a) _ (seg a j) (fun _ h => (mem_filter.mp h).2)
        intro b _; exact extension_fiber (fun v => (hd v).2) haj _ (fun p h => hr p (mem_filter.mp h).1) b
      calc W*(Bad a).card ≤ W*((H a).card*(K*d)^(L-j)) := Nat.mul_le_mul_left _ hbad
           _ = (J*(H a).card)*d^(L-j) := by dsimp [J]; rw [Nat.mul_pow]; ring
           _ ≤ (Fintype.card U*d^j)*d^(L-j) := Nat.mul_le_mul_right _ he.le
           _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hjL]
    have hZ : 2*B*Z.card ≤ Fintype.card U*d^L := by
      obtain ⟨a,ha,hmax⟩ := I.exists_max_image (fun a => (Bad a).card) (by exact ⟨0,mem_range.mpr (by omega)⟩)
      have hh : Z.card ≤ (L+1)*(Bad a).card := calc
        Z.card ≤ _ := card_biUnion_le
        _ ≤ ∑ _ ∈ I,(Bad a).card := sum_le_sum hmax
        _ = I.card*(Bad a).card := by simp
        _ ≤ _ := by apply Nat.mul_le_mul_right; simp [I]
      exact (Nat.mul_le_mul_left (2*B) hh).trans (by rw [← mul_assoc]; exact hsmall a ha)
    let T := S \ Z
    have hsub : T ⊆ S := sdiff_subset
    refine ⟨T,fun p hp => hr _ (hsub hp),?_,?_⟩
    · have hsum := hc.trans (Nat.mul_le_mul_left B (card_le_card_sdiff_add_card (s := S) (t := Z)))
      change _ ≤ B*(T.card+Z.card) at hsum; change _ ≤ (2*B)*T.card
      change 2*B*Z.card ≤ Fintype.card U*d^(k+3) at hZ; nlinarith
    · intro a n hnj han; rcases hnj.lt_or_eq with hlt | rfl
      · exact (hcap _ _ (by omega) han).mono hsub (le_max_left ..)
      · apply Bounded.mono (S := T) (F := f) _ Subset.rfl (le_max_right ..)
        apply cap_after_delete hsub; intro p hp hbad
        apply (mem_sdiff.mp hp).2; apply mem_biUnion.mpr
        have ha : a ∈ I := mem_range.mpr (by dsimp [L,j] at *; omega)
        exact ⟨a,ha,mem_filter.mpr ⟨hsub hp,hbad⟩⟩

end
end Erdos571.Work.WebCount
