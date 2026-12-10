import Submission.D713LightGraph
import Submission.D713LightScale
import Submission.D713LightCount

/-! Charge a weak diagonal at its light multiplicity before taking fibers at A.
Every surviving fiber gives a rectangle of real thin edges and strong transitions. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open SimpleGraph Finset Function Heavy Route Filter
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} (D : Deck G) {c C θ : ℝ}

omit [Fintype V] in
private theorem diag_oriented {f g : Tuple V} (hf : f ∈ D.books) (hg : g ∈ D.books)
    (e : diag f = diag g) : f A = g A ∧ f V₁ = g V₁ :=
  (Sym2.eq_iff.mp e).resolve_right fun h ↦ (by decide : A ≠ V₁) (D.sorted f hf g hg A V₁ h.1)

theorem diag_load {t : ℕ} (ht : (Fintype.card V:ℝ)^(1/256:ℝ) ≤ t) (e : Sym2 V) :
    ((light D).filter fun f ↦ diag f = e).card ≤ t := by
  let S := (light D).filter fun f ↦ diag f = e
  rcases S.eq_empty_or_nonempty with h|⟨g,hg⟩
  · change S.card ≤ t; simp [h]
  obtain ⟨hg,eg⟩ := mem_filter.mp hg
  obtain ⟨b,nh⟩ := mem_sdiff.mp hg
  have le : (D.mulPair g:ℝ) < (Fintype.card V:ℝ)^(1/256:ℝ) := lt_of_not_ge fun h ↦ nh (mem_filter.mpr ⟨b,h⟩)
  apply (card_le_card (t := Heavy.batch D g) ?_).trans (Nat.cast_le.mp (le.le.trans ht))
  intro f hf; obtain ⟨h,e'⟩ := mem_filter.mp hf; have hb := (mem_sdiff.mp h).1
  exact mem_filter.mpr ⟨hb,diag_oriented D hb b (e'.trans eg.symm)⟩

structure RealBeds (D : Deck G) (θ : ℝ) (K t : ℕ) extends Beds V t where
  strong : ∀ a x, x ∈ X a → Strong (graph D) (label D θ) len K x a
  xr : ∀ a x, x ∈ X a → HasRole D V₁ x ∧ HasRole D A a
  thin : ∀ a y, y ∈ Y a → G.Adj a y ∧ HasRole D B y

theorem beds {t K : ℕ} (ht : 4 ≤ t) (hnum : Fintype.card V ≤ t^256)
    (hmul : (Fintype.card V:ℝ)^(1/256:ℝ) ≤ t) (hbooks : 4*t^382 ≤ D.books.card)
    (hcap : ∀ x, (D.atName x).card ≤ t^129)
    (hweak : (weakEdges (graph D) (label D θ) len K).card ≤ t^259)
    (many : ¬ D.books.card ≤ 2*D.heavy.card) : Nonempty (RealBeds D θ K t) := by
  have hp : 1 ≤ t := by omega
  let W := weakEdges (graph D) (label D θ) len K
  let bad := (light D).filter fun f ↦ diag f ∈ W
  let S := light D \ bad
  have load := card_le_mul_card_image_of_maps_to (f := diag) (s := bad) (t := W) (fun _ hf ↦ (mem_filter.mp hf).2) t (by
    intro e _; exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (diag_load D hmul e))
  have loss : bad.card ≤ t^382 := load.trans ((Nat.mul_le_mul_left t hweak).trans (slack hp le_rfl (by decide)))
  have count : t^382 ≤ S.card := by
    have h := card_sdiff_add_card_eq_card (filter_subset (fun f ↦ diag f ∈ W) (light D))
    have h' := card_sdiff_add_card_eq_card (show D.heavy ⊆ D.books from filter_subset ..)
    change S.card + bad.card = (light D).card at h; change (light D).card + D.heavy.card = D.books.card at h'; omega
  let F (a : V) := S.filter (fun f ↦ f A = a)
  let P (a : V) := D.books.filter (fun f ↦ f A = a)
  let X (a : V) := (F a).image (fun f ↦ f V₁)
  let Y (a : V) := (P a).image (fun f ↦ f B)
  have sl : S ⊆ light D := sdiff_subset; have sb : S ⊆ D.books := sl.trans sdiff_subset
  have sub a : F a ⊆ P a := filter_subset_filter _ sb
  have cap a : (P a).card ≤ t^129 := (card_le_card (show P a ⊆ D.atName a by
    intro f hf; obtain ⟨hf,e⟩ := mem_filter.mp hf; exact mem_filter.mpr ⟨hf,A,e⟩)).trans (hcap a)
  let H := univ.filter fun a ↦ t^125 ≤ (F a).card
  have hn : t^252 ≤ H.card := by
    have sum := split_sum univ (fun a ↦ (F a).card) (t^125) (t^129) (fun a _ ↦ (card_le_card (sub a)).trans (cap a))
    rw [← card_eq_sum_card_fiberwise (s := S) (t := univ) (f := fun f ↦ f A) (by simp)] at sum
    rw [card_univ] at sum; change S.card ≤ _ + H.card*t^129 at sum
    by_contra! lt; have b := Nat.mul_le_mul_right (t^129) lt.le; have b' := Nat.mul_le_mul_right (t^125) hnum
    rw [← pow_add] at b b'; have gap := slack hp ht (by decide : 381<382)
    have pos : 0 < t^381 := pow_pos hp _; norm_num1 at b b'; omega
  have low a (ha : a ∈ H) : t^124 ≤ (X a).card := by
    have z := card_le_mul_card_image (f := fun f : Tuple V ↦ f V₁) (F a) t (by
      intro x _; apply (card_le_card (t := (light D).filter fun f ↦ diag f = s(a,x)) ?_).trans (diag_load D hmul _)
      intro f hf; obtain ⟨hf,ex⟩ := mem_filter.mp hf; obtain ⟨hs,ea⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨sl hs,by change s(f A,f V₁) = _; rw [ea,ex]⟩)
    exact Nat.le_of_mul_le_mul_left (by simpa [pow_succ'] using ((mem_filter.mp ha).2.trans z)) (by omega : 0 < t)
  have yc a : (Y a).card = (P a).card := card_image_of_injOn (by
    intro f hf g hg e; obtain ⟨hf,ef⟩ := mem_filter.mp hf; obtain ⟨hg,eg⟩ := mem_filter.mp hg
    exact D.apart _ hf _ hg _ _ spine (ef.trans eg.symm) e)
  refine ⟨⟨⟨H,X,Y,hn,low,fun a ha ↦ (mem_filter.mp ha).2.trans ((card_le_card (sub a)).trans_eq (yc a).symm),
    fun a ↦ card_image_le.trans ((card_le_card (sub a)).trans (cap a)),fun a ↦ card_image_le.trans (cap a)⟩,?_,?_,?_⟩⟩
  · rintro a x hx; obtain ⟨f,hf,rfl⟩ := mem_image.mp hx; obtain ⟨hs,rfl⟩ := mem_filter.mp hf
    apply strong_of_not_weak
    · exact ⟨f,sl hs,Sym2.eq_swap ..⟩
    · rw [Sym2.eq_swap]; exact fun he ↦ (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨sl hs,he⟩)
  · rintro a x hx; obtain ⟨f,hf,rfl⟩ := mem_image.mp hx; obtain ⟨hs,rfl⟩ := mem_filter.mp hf
    exact ⟨⟨_,sb hs,rfl⟩,_,sb hs,rfl⟩
  · rintro a y hy; obtain ⟨f,hf,rfl⟩ := mem_image.mp hy; obtain ⟨hb,rfl⟩ := mem_filter.mp hf
    exact ⟨D.legal _ hb _ _ spine,_,hb,rfl⟩

theorem abundance (c C θ : ℝ) (hc : 0<c) (hC : 0<C) (hθ : 0<θ) (K m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (D : Deck G), D.Regular c C →
      ¬ D.books.card ≤ 2*D.heavy.card → ∃ t ≥ m, n ≤ t^256 ∧ 0 < n ∧
        1 ≤ θ*(c*Real.sqrt n) ∧ Nonempty (RealBeds D θ K t) := by
  let q := quota c C θ
  obtain ⟨B₀,hB,est⟩ := weak_estimate q K 16384 le_rfl
  filter_upwards [scale c C θ B₀ hc hθ hB (2^(2+q+K)) (max m 4)] with n hn
  obtain ⟨t,ht,pos,num,hmul,hbooks,hcap,hw,large⟩ := hn
  intro G D reg many
  refine ⟨t,by omega,num,pos,large,beds D (by omega) (by simpa using num) (by simpa using hmul) ?_ ?_ ?_ many⟩
  · apply (Nat.cast_le (α := ℝ)).mp; exact hbooks.trans (by simpa only [Fintype.card_fin] using reg.1)
  · intro x; apply (Nat.cast_le (α := ℝ)).mp; apply le_trans _ hcap; simpa only [Fintype.card_fin] using atName_upper D hC.le reg x
  · exact (est (graph D) (label D θ) (shore D) (cross D) (local_bound D reg hc hC hθ (by simpa using pos)) (by simpa using pos)).trans (by simpa only [Fintype.card_fin] using hw)
end
end D713.Pack.Light
