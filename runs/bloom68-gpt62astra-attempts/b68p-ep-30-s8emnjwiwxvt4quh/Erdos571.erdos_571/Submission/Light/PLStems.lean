import Submission.Light.PLThree

/-! # Pinning the direct root and exposing many rich hubs -/
namespace PP.PL
open Finset SimpleGraph Filter
noncomputable section
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : ℕ} {z x : V}

@[simp] lemma mem_rays {p : V×V} : p ∈ rays G B z x ↔ G.Adj x p.1 ∧ G.Adj p.1 p.2 ∧
    z≠p.1 ∧ x≠p.2 ∧ codeg G z p.1≤B ∧ codeg G x p.2≤B := by simp [rays]

theorem ray_left (v : V) : (slice (rays G B z x) Prod.fst v).card ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree]; apply card_le_card_of_injOn Prod.snd
  · rintro ⟨a,b⟩ h; obtain ⟨hr,rfl⟩ := mem_slice.mp h; exact (G.mem_neighborFinset ..).mpr (mem_rays.mp hr).2.1
  · rintro ⟨a,b⟩ ha ⟨e,f⟩ he hh
    exact Prod.ext ((mem_slice.mp ha).2.trans (mem_slice.mp he).2.symm) hh

theorem ray_right (v : V) : (slice (rays G B z x) Prod.snd v).card ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree]; apply card_le_card_of_injOn Prod.fst
  · rintro ⟨a,b⟩ h; obtain ⟨hr,rfl⟩ := mem_slice.mp h; exact (G.mem_neighborFinset ..).mpr (mem_rays.mp hr).2.1.symm
  · rintro ⟨a,b⟩ ha ⟨e,f⟩ he hh; exact Prod.ext hh ((mem_slice.mp ha).2.trans (mem_slice.mp he).2.symm)

theorem ray_mult (v : V) : (slice (rays G B z x) Prod.snd v).card ≤ B := by
  by_cases hh : codeg G x v ≤ B
  · apply le_trans _ hh; unfold codeg; apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a,b⟩ h; obtain ⟨hr,rfl⟩ := mem_slice.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_rays.mp hr).1,(mem_rays.mp hr).2.1.symm⟩
    · rintro ⟨a,b⟩ ha ⟨e,f⟩ he hh; exact Prod.ext hh ((mem_slice.mp ha).2.trans (mem_slice.mp he).2.symm)
  · have hem : slice (rays G B z x) Prod.snd v=∅ := eq_empty_iff_forall_notMem.mpr (by
      rintro ⟨a,b⟩ h; obtain ⟨hr,rfl⟩ := mem_slice.mp h; exact hh (mem_rays.mp hr).2.2.2.2.2)
    simp [hem]

lemma ray_cap {D : ℕ} (hg : ∀ v, G.degree v ≤ D) : (rays G B z x).card ≤ D^2 := by
  have hsub : (rays G B z x).image Prod.fst ⊆ G.neighborFinset x := by
    intro v hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv; exact (G.mem_neighborFinset ..).mpr (mem_rays.mp hp).1
  have hle := (card_le_card hsub).trans ((G.card_neighborFinset_eq_degree x).le.trans (hg x))
  rw [pow_two]
  exact (card_le_fibres _ Prod.fst (fun v _ => (ray_left v).trans (hg v))).trans (Nat.mul_le_mul_right _ hle)

/-- Control a joint restriction to the two fixed stem positions by the actual ray count. -/
theorem stem_slice {S : Finset (Quad V)} (hS : ∀ p∈S, (p.1.2,p.2.2) ∈ rays G B p.2.1 p.1.1)
    (e : V×V) : (slice S stem e).card ≤ (rays G B e.1 e.2).card := by
  apply card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
  · rintro p hp; obtain ⟨h,rfl⟩ := mem_slice.mp hp; exact hS p h
  · rintro p hp p' hp' he
    have hh := (mem_slice.mp hp).2.trans (mem_slice.mp hp').2.symm
    rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩; rcases p' with ⟨⟨a',b'⟩,⟨c',d'⟩⟩
    simp only [stem,Prod.mk.injEq] at *; tauto

private theorem rich_stems {K q : ℕ} (w : Host K) (hK : 0<K) (hn : 0<w.n) (hd : 0<w.d)
    (h : w.n*w.d^3 ≤ q*(good3 w.G w.col w.b w.B).card) :
    ∃ z, ∃ X ⊆ w.G.neighborFinset z, w.d ≤ (2*q*K^2)*X.card ∧ ∀ x ∈ X, w.col x=w.b ∧
      w.d^2 ≤ (2*q*K)*(rays w.G w.B z x).card := by
  letI : DecidableEq (Fin w.n) := fun _ _ => propDecidable _
  have cardn (s : Finset (Fin w.n)) : s.card ≤ w.n := by simpa using card_le_univ s
  let S := good3 w.G w.col w.b w.B
  let rich (e : Fin w.n × Fin w.n) := w.d^2 ≤ 2*q*K*(rays w.G w.B e.1 e.2).card
  let H := S.filter fun p => rich (stem p)
  let R := S.filter fun p => ¬ rich (stem p)
  have hsplit : H.card+R.card = S.card := card_filter_add_card_filter_not ..
  have hpi : (S.image stem).card ≤ w.n*(K*w.d) := by
    have f (z) : (slice (S.image stem) Prod.fst z).card ≤ K*w.d := by
      apply le_trans _ (w.deg z); rw [← card_neighborFinset_eq_degree]; apply card_le_card_of_injOn Prod.snd
      · rintro e he; obtain ⟨hm,rfl⟩ := mem_slice.mp he; obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
        exact (w.G.mem_neighborFinset ..).mpr (good3_spec hx).2.1
      · intro p hp p' hp' h; exact Prod.ext ((mem_slice.mp hp).2.trans (mem_slice.mp hp').2.symm) h
    exact (card_le_fibres _ Prod.fst (fun z _ => f z)).trans (Nat.mul_le_mul_right _ (cardn _))
  have sr (e) : 2*q*K*(slice R stem e).card ≤ w.d^2 := by
    by_cases he : rich e
    · have hem : slice R stem e = ∅ := eq_empty_iff_forall_notMem.mpr (by intro p h; obtain ⟨hh,rfl⟩ := mem_slice.mp h; exact (mem_filter.mp hh).2 he)
      simp [hem]
    · exact (Nat.mul_le_mul_left _ (stem_slice (fun p hp => (good3_spec (mem_filter.mp hp).1).2.2) e)).trans (le_of_lt (Nat.lt_of_not_ge he))
  have hr : (2*q*K)*R.card ≤ w.n*(K*w.d)*w.d^2 := by
    have heq := card_eq_sum_card_image stem R
    calc _ = ∑ e ∈ R.image stem, (2*q*K)*(slice R stem e).card := by rw [← mul_sum]; congr 1; rw [heq]; apply sum_congr rfl; intro i _; congr 1; ext; simp [slice]
         _ ≤ (R.image stem).card*w.d^2 := sum_le_card_nsmul _ _ _ (fun e _ => sr e)
         _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (image_subset_image (filter_subset ..))).trans hpi)
  have hR : 2*q*R.card ≤ w.n*w.d^3 := Nat.le_of_mul_le_mul_left (c := K) (by nlinarith only [hr]) hK
  have hH : w.n*w.d^3 ≤ (2*q)*H.card := by change _ ≤ q*S.card at h; nlinarith only [h,hR,congrArg (2*q*·) hsplit]
  have hi (p) (hp : p∈H) := good3_spec (mem_filter.mp hp).1
  let port (p : Quad (Fin w.n)) := p.2.1
  let key (p : Quad (Fin w.n)) := p.1.1
  obtain ⟨z,hz,hcard⟩ := project_core (a := 0) (r := 2) (u := 1) H port key hn hd hH
    (by simp only [pow_zero,mul_one]; exact cardn _) (fun z _ x _ => by
      have hs : slice (slice H port z) key x ⊆ slice H stem (z,x) := by
        intro p hp; obtain ⟨hh,he⟩ := mem_slice.mp hp; obtain ⟨hh,he'⟩ := mem_slice.mp hh
        exact mem_slice.mpr ⟨hh,Prod.ext he' he⟩
      exact ((card_le_card hs).trans (stem_slice (fun p hp => (hi p hp).2.2) (z,x))).trans (ray_cap w.deg))
  refine ⟨z,(slice H port z).image key,?_,by simpa using hcard,?_⟩
  · intro x hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx; obtain ⟨hh,rfl⟩ := mem_slice.mp hp
    exact (w.G.mem_neighborFinset ..).mpr (hi p hh).2.1
  · intro x hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx; obtain ⟨hh,rfl⟩ := mem_slice.mp hp
    exact ⟨(hi p hh).1,(mem_filter.mp hh).2⟩

/-- The private root z is fixed once; both the number of available hubs and
the number of available light rays at *each* hub have B-independent prefactors. -/
theorem stems {β c : ℝ} (hb : 0≤β) (hc : 0<c) (K : ℕ) (hK : 1≤K) : ∃ H : ℕ, 0<H ∧
    ∀ᶠ w in regime β K, w.Dense c → ∃ z, ∃ X ⊆ w.G.neighborFinset z,
      w.d ≤ H*X.card ∧ ∀ x∈X, w.col x=w.b ∧ w.d^2 ≤ H*(rays w.G w.B z x).card := by
  obtain ⟨q,hq,h⟩ := good3_many hb hc K
  refine ⟨2*q*K^2,by positivity,?_⟩
  filter_upwards [h,eventually_degree hb K (fun _ => 1),eventually_order β K (fun _ => 1)] with w he hd hn
  intro hdens
  obtain ⟨z,X,hX,hh,hr⟩ := rich_stems w hK hn hd (he hdens)
  exact ⟨z,X,hX,hh,fun x hx => ⟨(hr x hx).1,(hr x hx).2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2≠0) K)))⟩⟩

end
end PP.PL
